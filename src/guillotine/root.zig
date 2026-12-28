//! Guillotine Zig DSL frontend: public entry points for the Zig 0.17.1 fork.
//!
//!   maybeLower    called before `Ast.parse` (compiler, `ast-check`, `fmt` guard)
//!   cmdDslExpand  `zig dsl-expand [--strict] <file>`: print the lowered Zig
//!   cmdDslCheck   `zig dsl-check <paths...>`: lint and validate, exit 0 or 1

const std = @import("std");

pub const lower = @import("lower.zig");
pub const tigerstyle = @import("tigerstyle.zig");
pub const smt_verify = @import("smt_verify.zig");
pub const maybeLower = lower.maybeLower;
pub const cmdVerify = smt_verify.cmdVerify;

const max_source_bytes = 64 * 1024 * 1024;

fn readSource(gpa: std.mem.Allocator, io: std.Io, path: []const u8) ![:0]u8 {
    return std.Io.Dir.cwd().readFileAllocOptions(io, path, gpa, .limited(max_source_bytes), .of(u8), 0);
}

/// `args` is `[--strict] <file>`. Writes the lowered Zig to stdout.
pub fn cmdDslExpand(gpa: std.mem.Allocator, io: std.Io, args: []const []const u8) !void {
    var strict = false;
    var path: ?[]const u8 = null;
    for (args) |arg| {
        if (std.mem.eql(u8, arg, "--strict")) {
            strict = true;
        } else if (path == null) {
            path = arg;
        } else return error.TooManyArguments;
    }
    const file_path = path orelse return error.MissingFilePath;

    const source = try readSource(gpa, io, file_path);
    defer gpa.free(source);
    const result = try lower.maybeLower(gpa, source, std.mem.endsWith(u8, file_path, ".zon"), strict);
    defer result.deinit(gpa);

    var buffer: [4096]u8 = undefined;
    var stdout = std.Io.File.stdout().writer(io, &buffer);
    try stdout.interface.writeAll(result.source);
    try stdout.interface.flush();
}

/// `args` is one or more files or directories (searched recursively for
/// `.zig` files). Each directory must contain a source file. Prints `file:line:col: error [rule]: message` to stderr and
/// returns 1 when anything was reported, else 0.
pub fn cmdDslCheck(gpa: std.mem.Allocator, io: std.Io, args: []const []const u8) !u8 {
    var buffer: [4096]u8 = undefined;
    var stderr = std.Io.File.stderr().writer(io, &buffer);
    const code = try dslCheck(gpa, io, args, &stderr.interface);
    try stderr.interface.flush();
    return code;
}

/// `cmdDslCheck` with the report written to `w`.
pub fn dslCheck(gpa: std.mem.Allocator, io: std.Io, args: []const []const u8, w: *std.Io.Writer) !u8 {
    if (args.len == 0) {
        try w.writeAll("usage: zig dsl-check <file-or-directory>...\n");
        return 1;
    }
    var problems: usize = 0;
    for (args) |arg| problems += try checkPath(gpa, io, arg, w);
    return if (problems == 0) 0 else 1;
}

fn checkPath(gpa: std.mem.Allocator, io: std.Io, path: []const u8, w: *std.Io.Writer) !usize {
    const cwd = std.Io.Dir.cwd();
    const stat = cwd.statFile(io, path, .{}) catch |err| {
        try w.print("{s}: error [io]: {s}\n", .{ path, @errorName(err) });
        return 1;
    };
    if (stat.kind != .directory) return checkFile(gpa, io, path, w);

    var dir = cwd.openDir(io, path, .{ .iterate = true }) catch |err| {
        try w.print("{s}: error [io]: {s}\n", .{ path, @errorName(err) });
        return 1;
    };
    defer dir.close(io);
    var walker = try dir.walk(gpa);
    defer walker.deinit();
    var problems: usize = 0;
    var found_source = false;
    while (try walker.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.path, ".zig")) continue;
        found_source = true;
        const full = try std.fs.path.join(gpa, &.{ path, entry.path });
        defer gpa.free(full);
        problems += try checkFile(gpa, io, full, w);
    }
    if (!found_source) {
        try w.print("{s}: error [input]: no .zig files found\n", .{path});
        return 1;
    }
    return problems;
}

fn checkFile(gpa: std.mem.Allocator, io: std.Io, path: []const u8, w: *std.Io.Writer) !usize {
    const source = readSource(gpa, io, path) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => {
            try w.print("{s}: error [io]: {s}\n", .{ path, @errorName(err) });
            return 1;
        },
    };
    defer gpa.free(source);
    return checkSource(gpa, path, source, w);
}

/// Checks one source text: TigerStyle rules (always on here), malformed DSL
/// declarations, and syntax errors in the lowered Zig. Returns the number of
/// problems printed. Lowering preserves lines, so every location is a
/// location in `source`.
pub fn checkSource(gpa: std.mem.Allocator, path: []const u8, source: [:0]const u8, w: *std.Io.Writer) !usize {
    var problems: usize = 0;

    const violations = try tigerstyle.check(gpa, source);
    defer gpa.free(violations);
    for (violations) |v| {
        try w.print("{s}:{d}:{d}: error [{s}]: {s}\n", .{ path, v.line, v.col, v.rule, v.message });
    }
    problems += violations.len;

    var diags: std.ArrayList(lower.Diagnostic) = .empty;
    defer diags.deinit(gpa);
    const lowered = try lower.lowerWithDiagnostics(gpa, source, false, &diags);
    defer lowered.deinit(gpa);
    for (diags.items) |d| {
        try w.print("{s}:{d}:{d}: error [dsl]: {s}\n", .{ path, d.line, d.col, d.message });
    }
    problems += diags.items.len;
    // A malformed declaration is left in place and would only repeat itself
    // as a syntax error.
    if (diags.items.len > 0) return problems;

    var tree = try std.zig.Ast.parse(gpa, lowered.source, .{});
    defer tree.deinit(gpa);
    for (tree.errors) |parse_error| {
        if (parse_error.is_note) continue;
        const loc = tree.tokenLocation(0, parse_error.token);
        try w.print("{s}:{d}:{d}: error [syntax]: ", .{ path, loc.line + 1, loc.column + 1 });
        try tree.renderError(parse_error, w);
        try w.writeAll("\n");
        problems += 1;
    }
    return problems;
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

const testing = std.testing;

/// Declarations every lowered handler refers to, so AstGen resolves all names.
const prelude =
    \\const FrameType = @import("frame.zig").Frame;
    \\const Dispatch = FrameType.Dispatch;
    \\const WordType = FrameType.WordType;
    \\const handler_abi = @import("handler_abi.zig");
    \\const N = @import("navigation.zig");
    \\const verified_ops = @import("verified_ops.zig");
    \\const helpers = @import("helpers.zig");
    \\
;

const sig = "(self: *FrameType, cursor: [*]const Dispatch.Item, sp: [*]WordType, gas: FrameType.GasType, " ++
    "t0: u64, t1: u64, t2: u64, t3: u64) callconv(handler_abi.handler_cc) handler_abi.ExitCode { ";

fn firstZirError(src: [:0]const u8, tree: std.zig.Ast, zir: std.zig.Zir) struct { line: usize, msg: []const u8 } {
    const Zir = std.zig.Zir;
    const payload_index = zir.extra[@backingInt(Zir.ExtraIndex.compile_errors)];
    const header = zir.extraData(Zir.Inst.CompileErrors, payload_index);
    const item = zir.extraData(Zir.Inst.CompileErrors.Item, header.end);
    const offset = if (item.data.node.unwrap()) |node|
        tree.nodeToSpan(node).main
    else if (item.data.token.unwrap()) |token|
        tree.tokenStart(token) + item.data.byte_offset
    else
        0;
    return .{
        .line = std.zig.findLineColumn(src, offset).line + 1,
        .msg = zir.nullTerminatedString(item.data.msg),
    };
}

/// Parses `src` and runs AstGen; fails the test on any syntax or ZIR error.
fn expectValidZig(src: [:0]const u8) !void {
    const gpa = testing.allocator;
    var tree = try std.zig.Ast.parse(gpa, src, .{});
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        const loc = tree.tokenLocation(0, tree.errors[0].token);
        std.debug.print( // @allow-tigerstyle: test failure diagnostics
            "parse error at line {d} col {d} ({s}) in:\n{s}\n", .{
                loc.line + 1, loc.column + 1, @tagName(tree.errors[0].tag), src,
            });
        return error.TestUnexpectedParseError;
    }
    var zir = try std.zig.AstGen.generate(gpa, tree);
    defer zir.deinit(gpa);
    if (zir.hasCompileErrors()) {
        const e = firstZirError(src, tree, zir);
        std.debug.print( // @allow-tigerstyle: test failure diagnostics
            "ZIR error at line {d}: {s}\nin:\n{s}\n", .{ e.line, e.msg, src });
        return error.TestUnexpectedZirError;
    }
}

/// Expects AstGen to reject `src` with a first error on `line` containing `needle`.
fn expectZirError(src: [:0]const u8, line: usize, needle: []const u8) !void {
    const gpa = testing.allocator;
    var tree = try std.zig.Ast.parse(gpa, src, .{});
    defer tree.deinit(gpa);
    try testing.expectEqual(@as(usize, 0), tree.errors.len);
    var zir = try std.zig.AstGen.generate(gpa, tree);
    defer zir.deinit(gpa);
    try testing.expect(zir.hasCompileErrors());
    const e = firstZirError(src, tree, zir);
    try testing.expectEqual(line, e.line);
    try expectContains(e.msg, needle);
}

fn expectContains(haystack: []const u8, needle: []const u8) !void {
    if (std.mem.find(u8, haystack, needle) == null) {
        std.debug.print( // @allow-tigerstyle: test failure diagnostics
            "\nexpected to find:\n{s}\nin:\n{s}\n", .{ needle, haystack });
        return error.TestExpectedContains;
    }
}

fn expectAbsent(haystack: []const u8, needle: []const u8) !void {
    if (std.mem.find(u8, haystack, needle) != null) {
        std.debug.print( // @allow-tigerstyle: test failure diagnostics
            "\nexpected NOT to find:\n{s}\nin:\n{s}\n", .{ needle, haystack });
        return error.TestExpectedAbsent;
    }
}

/// 1-based line of the first occurrence of `needle`.
fn lineOf(haystack: []const u8, needle: []const u8) !usize {
    const index = std.mem.find(u8, haystack, needle) orelse {
        std.debug.print( // @allow-tigerstyle: test failure diagnostics
            "\nmissing:\n{s}\nin:\n{s}\n", .{ needle, haystack });
        return error.TestExpectedContains;
    };
    return std.mem.countScalar(u8, haystack[0..index], '\n') + 1;
}

/// Returns line `n` (1-based) of `text`.
fn lineAt(text: []const u8, n: usize) []const u8 {
    var it = std.mem.splitScalar(u8, text, '\n');
    var k: usize = 1;
    while (it.next()) |line| : (k += 1) if (k == n) return line;
    return "";
}

/// Lowers DSL `src`, and checks the invariants every lowering must hold:
/// the output is owned, has the same line count, keeps each of `anchors` on
/// its original line, and is valid Zig through AstGen.
fn lowerOk(src: [:0]const u8, anchors: []const []const u8) !lower.LowerResult {
    const result = try maybeLower(testing.allocator, src, false, false);
    errdefer result.deinit(testing.allocator);
    try testing.expect(result.owned);
    try testing.expectEqual(std.mem.countScalar(u8, src, '\n'), std.mem.countScalar(u8, result.source, '\n'));
    for (anchors) |anchor| {
        try testing.expectEqual(try lineOf(src, anchor), try lineOf(result.source, anchor));
    }
    try expectValidZig(result.source);
    return result;
}

test "pure Zig passes through with zero allocations" {
    const src: [:0]const u8 =
        \\const std = @import("std");
        \\// This spec mentions opcode, fusion, brand, theorem, requires, ensures and refines.
        \\const doc = "pub opcode add(.ADD) |a, b| => a + b; brand X = u8; theorem t(x: u8) {}";
        \\pub fn main() void {
        \\    std.debug.print("{s}\n", .{doc});
        \\}
        \\
    ;
    // The failing allocator proves the pass-through path never allocates.
    const result = try maybeLower(testing.failing_allocator, src, false, false);
    try testing.expect(!result.owned);
    try testing.expectEqual(src.ptr, result.source.ptr);
    try testing.expect(!lower.needsLowering(src));

    const zon: [:0]const u8 = ".{ .opcode = \"pub opcode add(.ADD) || => 0;\" }";
    const zon_result = try maybeLower(testing.failing_allocator, zon, true, true);
    try testing.expect(!zon_result.owned);
    try testing.expectEqual(zon.ptr, zon_result.source.ptr);
}

test "contextual keywords stay ordinary identifiers" {
    const src: [:0]const u8 =
        \\const opcode = 1;
        \\const fusion = 2;
        \\const brand = 3;
        \\const theorem = 4;
        \\const requires = 5;
        \\const ensures = 6;
        \\const refines = 7;
        \\const spec = 8;
        \\const Entry = struct { opcode: u8, fusion: bool = false, halt: u8 = 0, jump: u8 = 0 };
        \\fn requiresCheck(x: u8) u8 {
        \\    return x;
        \\}
        \\pub fn total(e: Entry) usize {
        \\    const jump = e.jump;
        \\    const halt = e.halt + jump;
        \\    const tailcall = requiresCheck(halt);
        \\    return opcode + fusion + brand + theorem + requires + ensures + refines + spec + e.opcode + tailcall;
        \\}
        \\
    ;
    const result = try maybeLower(testing.failing_allocator, src, false, false);
    try testing.expect(!result.owned);
    try testing.expectEqual(src.ptr, result.source.ptr);
    try expectValidZig(src);

    // Next to a real DSL declaration the same identifiers still pass untouched.
    const mixed: [:0]const u8 = prelude ++
        \\const opcode = 1;
        \\const Entry = struct { opcode: u8, fusion: bool, brand: u8, theorem: u8, spec: u8, halt: u8, jump: u8 };
        \\pub opcode push0(.PUSH0) || => opcode;
        \\pub fn read(e: Entry) u8 {
        \\    const jump = e.jump;
        \\    const halt = e.halt;
        \\    return e.opcode + e.brand + e.theorem + e.spec + jump + halt + @intFromBool(e.fusion);
        \\}
        \\
    ;
    const lowered = try lowerOk(mixed, &.{ "const opcode = 1;", "const jump = e.jump;", "const halt = e.halt;" });
    defer lowered.deinit(testing.allocator);
    try expectContains(lowered.source, "const Entry = struct { opcode: u8, fusion: bool, brand: u8, theorem: u8, spec: u8, halt: u8, jump: u8 };");
    try expectContains(lowered.source, "s.push_unsafe(opcode);");
}

test "opcode form A: expression handlers with 0 to 3 inputs" {
    const src: [:0]const u8 = prelude ++
        \\pub opcode add(.ADD) |top, second| => top +% second;
        \\pub opcode iszero(.ISZERO) |value| => @intFromBool(value == 0);
        \\pub opcode push0(.PUSH0) || => 0;
        \\pub opcode addmod(.ADDMOD) |a, b, modulus| => helpers.addmod(a, b, modulus);
        \\pub opcode @"and"(.AND) |a, b| => a & b;
        \\opcode second_only(.SWAPPOP) |_, keep| => keep;
        \\
    ;
    const result = try lowerOk(src, &.{ "top +% second;", "@intFromBool(value == 0)", "helpers.addmod(a, b, modulus)" });
    defer result.deinit(testing.allocator);
    const out = result.source;

    try testing.expectEqualStrings(
        "pub fn add" ++ sig ++ "var s = N.StackView.init(sp, t0, t1, t2, t3); N.before(self, .ADD, cursor, s, gas); " ++
            "comptime { if (@hasDecl(FrameType, \"verifyOpcodeStackEffect\")) FrameType.verifyOpcodeStackEffect(.ADD, 2, 1); } " ++
            "const top = s.tos; const second = s.sp[1]; s.sp += 1; s.tos = top +% second; return N.next(self, .ADD, cursor, s, gas); }",
        lineAt(out, try lineOf(out, "pub fn add(")),
    );
    try testing.expectEqualStrings(
        "pub fn iszero" ++ sig ++ "var s = N.StackView.init(sp, t0, t1, t2, t3); N.before(self, .ISZERO, cursor, s, gas); " ++
            "comptime { if (@hasDecl(FrameType, \"verifyOpcodeStackEffect\")) FrameType.verifyOpcodeStackEffect(.ISZERO, 1, 1); } " ++
            "const value = s.tos; s.tos = @intFromBool(value == 0); return N.next(self, .ISZERO, cursor, s, gas); }",
        lineAt(out, try lineOf(out, "pub fn iszero(")),
    );
    try expectContains(out, "verifyOpcodeStackEffect(.PUSH0, 0, 1); } s.push_unsafe(0); return N.next(self, .PUSH0, cursor, s, gas); }");
    try expectContains(out, "verifyOpcodeStackEffect(.ADDMOD, 3, 1); } const a = s.tos; const b = s.sp[1]; const modulus = s.sp[2]; " ++
        "s.sp += 2; s.tos = helpers.addmod(a, b, modulus); return N.next(self, .ADDMOD, cursor, s, gas); }");
    try expectContains(out, "pub fn @\"and\"(self: *FrameType");
    // `_` binds nothing but still counts as an input.
    try expectContains(out, "verifyOpcodeStackEffect(.SWAPPOP, 2, 1); } const keep = s.sp[1]; s.sp += 1; s.tos = keep;");
    try expectAbsent(out, "opcode add");
}

test "opcode form B: value block with charge_gas, tailcall and return" {
    const src: [:0]const u8 = prelude ++
        \\pub opcode div(.DIV) |top, second| -> WordType {
        \\    charge_gas(helpers.cost(top));
        \\    if (helpers.anyWide(.{ top, second })) tailcall div_wide;
        \\    if (second == 0) return 0;
        \\    return helpers.div64(@truncate(top), @truncate(second));
        \\}
        \\pub opcode gasleft(.GAS) || -> WordType {
        \\    const Local = struct {
        \\        fn widen(x: u64) WordType {
        \\            return x;
        \\        }
        \\    };
        \\    return Local.widen(helpers.gasWord(self));
        \\}
        \\const div_wide = helpers.div_wide;
        \\
    ;
    const result = try lowerOk(src, &.{
        "helpers.cost(top)",             "helpers.anyWide(", "if (second == 0)",
        "helpers.div64(@truncate(top),", "return x;",        "Local.widen(",
    });
    defer result.deinit(testing.allocator);
    const out = result.source;

    try testing.expectEqualStrings(
        "pub fn div" ++ sig ++ "var s = N.StackView.init(sp, t0, t1, t2, t3); var _gas = gas; _ = .{ self, cursor, &s, &_gas }; " ++
            "N.before(self, .DIV, cursor, s, _gas); " ++
            "comptime { if (@hasDecl(FrameType, \"verifyOpcodeStackEffect\")) FrameType.verifyOpcodeStackEffect(.DIV, 2, 1); } " ++
            "const top = s.tos; const second = s.sp[1]; const _op_res: WordType = _op_blk: {",
        lineAt(out, try lineOf(out, "pub fn div(")),
    );
    try testing.expectEqualStrings(
        "    if (comptime !FrameType.gas_checks_disabled) { _gas = verified_ops.chargeGasChecked(FrameType.GasType, _gas, helpers.cost(top)) " ++
            "orelse { @branchHint(.unlikely); return N.exit(self, .DIV, s, _gas, .out_of_gas); }; }",
        lineAt(out, try lineOf(out, "helpers.cost(top)")),
    );
    try testing.expectEqualStrings(
        "    if (helpers.anyWide(.{ top, second })) return @call(handler_abi.tail_mod, N.outlined(div_wide), " ++
            ".{ self, cursor, sp, _gas, t0, t1, t2, t3 });",
        lineAt(out, try lineOf(out, "helpers.anyWide(")),
    );
    try expectContains(out, "    if (second == 0) break :_op_blk 0;\n");
    try expectContains(out, "    break :_op_blk helpers.div64(@truncate(top), @truncate(second));\n");
    try expectContains(out, "}; s.sp += 1; s.tos = _op_res; return N.next(self, .DIV, cursor, s, _gas); }");
    // A `return` inside a nested fn is not the handler's return.
    try expectContains(out, "            return x;\n");
    try expectContains(out, "}; s.push_unsafe(_op_res); return N.next(self, .GAS, cursor, s, _gas); }");
}

test "opcode form C: outlined twin omits N.before and the stack-effect check" {
    const src: [:0]const u8 = prelude ++
        \\opcode div_wide(.DIV, .outlined) |top, second| => helpers.divWide(top, second);
        \\opcode quiet(.NOT, .no_trace) |a| => ~a;
        \\
    ;
    const result = try lowerOk(src, &.{"helpers.divWide(top, second)"});
    defer result.deinit(testing.allocator);
    try testing.expectEqualStrings(
        "fn div_wide" ++ sig ++ "var s = N.StackView.init(sp, t0, t1, t2, t3); const top = s.tos; const second = s.sp[1]; " ++
            "s.sp += 1; s.tos = helpers.divWide(top, second); return N.next(self, .DIV, cursor, s, gas); }",
        lineAt(result.source, 8),
    );
    try expectAbsent(result.source, "N.before");
    try expectAbsent(result.source, "verifyOpcodeStackEffect");
}

test "opcode form D: void handlers pop inputs; jump always exits, jumpi falls through" {
    const src: [:0]const u8 = prelude ++
        \\pub opcode pop(.POP) |_| -> void {}
        \\
        \\pub opcode jump(.JUMP) |dest| -> void {
        \\    const target = helpers.resolve(self, dest) orelse halt .invalid_jump;
        \\    jump target;
        \\}
        \\
        \\pub opcode jumpi(.JUMPI) |dest, condition| -> void {
        \\    if (condition == 0) return;
        \\    const target = helpers.resolve(self, dest) orelse halt .invalid_jump;
        \\    jump target;
        \\}
        \\
        \\pub opcode mstore(.MSTORE) |offset, value| -> void {
        \\    charge_gas(3);
        \\    if (offset > 1024) {
        \\        halt .out_of_gas;
        \\    }
        \\    helpers.store(self, offset, value);
        \\}
        \\
        \\pub opcode log0(.LOG0) |offset, size| -> void {
        \\    if (size == 0) return;
        \\    if (offset == 0) jump helpers.slow(self) else tailcall helpers.log_slow;
        \\}
        \\
    ;
    const result = try lowerOk(src, &.{
        "const target = helpers.resolve", "if (condition == 0)", "helpers.store(", "if (offset == 0)",
    });
    defer result.deinit(testing.allocator);
    const out = result.source;

    try testing.expectEqualStrings(
        "pub fn pop" ++ sig ++ "var s = N.StackView.init(sp, t0, t1, t2, t3); var _gas = gas; _ = .{ self, cursor, &s, &_gas }; " ++
            "N.before(self, .POP, cursor, s, _gas); " ++
            "comptime { if (@hasDecl(FrameType, \"verifyOpcodeStackEffect\")) FrameType.verifyOpcodeStackEffect(.POP, 1, 0); } " ++
            "_ = s.pop_unsafe();  return N.next(self, .POP, cursor, s, _gas); }",
        lineAt(out, 8),
    );

    // JUMP: every path exits, so no trailing N.next (Zig rejects unreachable code).
    const jump_line = try lineOf(out, "pub fn jump(");
    try expectContains(lineAt(out, jump_line), "verifyOpcodeStackEffect(.JUMP, 1, 0); } const dest = s.pop_unsafe(); ");
    try testing.expectEqualStrings(
        "    const target = helpers.resolve(self, dest) orelse return N.exit(self, .JUMP, s, _gas, .invalid_jump);",
        lineAt(out, jump_line + 1),
    );
    try testing.expectEqualStrings("    return N.jump(self, .JUMP, target, s, _gas);", lineAt(out, jump_line + 2));
    try testing.expectEqualStrings("}", lineAt(out, jump_line + 3));

    // JUMPI: `return;` continues to the next instruction; the tail still exits.
    const jumpi_line = try lineOf(out, "pub fn jumpi(");
    try expectContains(lineAt(out, jumpi_line), "const dest = s.pop_unsafe(); const condition = s.pop_unsafe(); ");
    try testing.expectEqualStrings(
        "    if (condition == 0) return N.next(self, .JUMPI, cursor, s, _gas);",
        lineAt(out, jumpi_line + 1),
    );
    try testing.expectEqualStrings("    return N.jump(self, .JUMPI, target, s, _gas);", lineAt(out, jumpi_line + 3));
    try testing.expectEqualStrings("}", lineAt(out, jumpi_line + 4));

    // MSTORE falls off the end, so N.next is appended on the closing line.
    try expectContains(out, "        return N.exit(self, .MSTORE, s, _gas, .out_of_gas);\n");
    try expectContains(out, "    helpers.store(self, offset, value);\n return N.next(self, .MSTORE, cursor, s, _gas); }");

    // `jump ... else tailcall ...` closes each primitive before the next clause.
    try expectContains(out, "    if (offset == 0) return N.jump(self, .LOG0, helpers.slow(self), s, _gas) else " ++
        "return @call(handler_abi.tail_mod, N.outlined(helpers.log_slow), .{ self, cursor, sp, _gas, t0, t1, t2, t3 });\n" ++
        " return N.next(self, .LOG0, cursor, s, _gas); }");
}

test "opcode form E: raw handlers keep return and get no N.before or N.next" {
    const src: [:0]const u8 = prelude ++
        \\pub opcode mload(.MLOAD, .raw) {
        \\    if (self.memory.word_in_bounds(s.peek_unsafe())) {
        \\        @branchHint(.likely);
        \\        N.before(self, .MLOAD, cursor, s, _gas);
        \\        s.set_top_unsafe(self.memory.load(s.peek_unsafe()));
        \\        return N.next(self, .MLOAD, cursor, s, _gas);
        \\    }
        \\    tailcall mload_general;
        \\}
        \\opcode mload_general(.MLOAD, .raw, .outlined) {
        \\    charge_gas(3);
        \\    halt .out_of_gas;
        \\}
        \\
    ;
    const result = try lowerOk(src, &.{ "@branchHint(.likely);", "s.set_top_unsafe(", "return N.next(self, .MLOAD, cursor, s, _gas);" });
    defer result.deinit(testing.allocator);
    const out = result.source;
    try testing.expectEqualStrings(
        "pub fn mload" ++ sig ++ "var s = N.StackView.init(sp, t0, t1, t2, t3); var _gas = gas; _ = .{ self, cursor, &s, &_gas }; ",
        lineAt(out, 8),
    );
    try expectContains(out, "        return N.next(self, .MLOAD, cursor, s, _gas);\n    }\n");
    try expectContains(out, "    return @call(handler_abi.tail_mod, N.outlined(mload_general), .{ self, cursor, sp, _gas, t0, t1, t2, t3 });\n}\n");
    try expectContains(out, "    return N.exit(self, .MLOAD, s, _gas, .out_of_gas);\n}\n");
    try testing.expectEqual(@as(usize, 1), std.mem.count(u8, out, "N.before("));
    try expectAbsent(out, "verifyOpcodeStackEffect");
}

test "multi-line handler headers keep the body on its lines" {
    const src: [:0]const u8 = prelude ++
        \\pub opcode addmod(
        \\    .ADDMOD,
        \\) |a, b, modulus| // three inputs
        \\    =>
        \\    helpers.addmod(a, b, modulus) // one output
        \\;
        \\pub opcode sdiv(.SDIV) |top, second|
        \\    -> WordType
        \\{
        \\    return helpers.sdiv(top, second);
        \\}
        \\const after = 1;
        \\
    ;
    const result = try lowerOk(src, &.{ "helpers.addmod(a, b, modulus)", "helpers.sdiv(top, second);", "const after = 1;" });
    defer result.deinit(testing.allocator);
    try expectContains(result.source, "s.sp += 2; s.tos = \n\n\n\nhelpers.addmod(a, b, modulus) // one output\n; return N.next(");
}

test "fusion forms: inline immediate, limbs, immediate + limbs, block and raw" {
    const src: [:0]const u8 = prelude ++
        \\pub fusion push_add_inline(.PUSH_ADD_INLINE) |imm: u64, top| => imm +% top;
        \\pub fusion push_and_inline(.PUSH_AND_INLINE) |val: u64, x| => x & val;
        \\pub fusion and_mask160(.AND_MASK160) |limbs: Limbs| => helpers.maskAddressLimbs(limbs);
        \\pub fusion push_shl_inline(.PUSH_SHL_INLINE) |shift: u64, w: Limbs| => helpers.shlLimbs(w, @truncate(shift));
        \\pub fusion push_mul_inline(.PUSH_MUL_INLINE) |imm: u64, top| -> WordType {
        \\    if (comptime WordType == u256) {
        \\        if ((t1 | t2 | t3) == 0) {
        \\            @branchHint(.likely);
        \\            return @as(u128, imm) * @as(u128, t0);
        \\        }
        \\    }
        \\    return @as(WordType, @truncate(imm)) *% top;
        \\}
        \\pub fusion jump_to_static_location(.JUMP_TO_STATIC_LOCATION, .raw) {
        \\    N.before(self, .JUMP_TO_STATIC_LOCATION, cursor, s, _gas);
        \\    return helpers.takeStaticJump(self, cursor[1], cursor[2].jump_dest, s, _gas);
        \\}
        \\
    ;
    const result = try lowerOk(src, &.{
        "imm +% top;",                    "helpers.maskAddressLimbs(limbs)", "helpers.shlLimbs(w,",
        "@as(u128, imm) * @as(u128, t0)", "*% top;",                         "helpers.takeStaticJump(",
    });
    defer result.deinit(testing.allocator);
    const out = result.source;

    try testing.expectEqualStrings(
        "pub fn push_add_inline" ++ sig ++ "var s = N.StackView.init(sp, t0, t1, t2, t3); N.before(self, .PUSH_ADD_INLINE, cursor, s, gas); " ++
            "const imm: u64 = cursor[1].push_inline.value; const top = s.tos; s.tos = imm +% top; " ++
            "return N.next(self, .PUSH_ADD_INLINE, cursor, s, gas); }",
        lineAt(out, 8),
    );
    try expectContains(out, "const val: u64 = cursor[1].push_inline.value; const x = s.tos; s.tos = x & val;");
    try testing.expectEqualStrings(
        "pub fn and_mask160" ++ sig ++ "N.before(self, .AND_MASK160, cursor, N.StackView.init(sp, t0, t1, t2, t3), gas); " ++
            "const limbs: [4]u64 = .{ t0, t1, t2, t3 }; const _fl: [4]u64 = helpers.maskAddressLimbs(limbs); " ++
            "const s = N.StackView.init(sp, _fl[0], _fl[1], _fl[2], _fl[3]); return N.next(self, .AND_MASK160, cursor, s, gas); }",
        lineAt(out, 10),
    );
    try testing.expectEqualStrings(
        "pub fn push_shl_inline" ++ sig ++ "N.before(self, .PUSH_SHL_INLINE, cursor, N.StackView.init(sp, t0, t1, t2, t3), gas); " ++
            "const shift: u64 = cursor[1].push_inline.value; const w: [4]u64 = .{ t0, t1, t2, t3 }; " ++
            "const _fl: [4]u64 = helpers.shlLimbs(w, @truncate(shift)); " ++
            "const s = N.StackView.init(sp, _fl[0], _fl[1], _fl[2], _fl[3]); return N.next(self, .PUSH_SHL_INLINE, cursor, s, gas); }",
        lineAt(out, 11),
    );
    try expectContains(out, "N.before(self, .PUSH_MUL_INLINE, cursor, s, _gas); const imm: u64 = cursor[1].push_inline.value; " ++
        "const top = s.tos; const _op_res: WordType = _op_blk: {");
    try expectContains(out, "            break :_op_blk @as(u128, imm) * @as(u128, t0);\n");
    try expectContains(out, "}; s.tos = _op_res; return N.next(self, .PUSH_MUL_INLINE, cursor, s, _gas); }");
    try expectContains(out, "pub fn jump_to_static_location" ++ sig ++ "var s = N.StackView.init(sp, t0, t1, t2, t3); var _gas = gas; _ = .{ self, cursor, &s, &_gas }; \n");
    try expectAbsent(out, "verifyOpcodeStackEffect");
}

test "brand: nominal and refined types lower on one line" {
    const src: [:0]const u8 =
        \\pub brand GasCost = u64;
        \\pub brand MemOffset = u32 where (off) => off <= 0xFFFFFF;
        \\brand ByteIndex = u8 where (idx)
        \\    => idx < 32;
        \\pub brand EvmWord = u256;
        \\const after = ByteIndex;
        \\
    ;
    const result = try lowerOk(src, &.{ "off <= 0xFFFFFF", "idx < 32", "const after" });
    defer result.deinit(testing.allocator);
    try testing.expectEqualStrings(
        "pub const GasCost = struct { raw: u64, pub inline fn wrap(v: u64) @This() { return .{ .raw = v }; } " ++
            "pub inline fn unwrap(self: @This()) u64 { return self.raw; } };",
        lineAt(result.source, 1),
    );
    try testing.expectEqualStrings(
        "pub const MemOffset = struct { raw: u32, pub inline fn is(off: u32) bool { return (off <= 0xFFFFFF); } " ++
            "pub inline fn make(off: u32) ?@This() { return if (is(off)) .{ .raw = off } else null; } " ++
            "pub inline fn makeUnchecked(off: u32) @This() { return .{ .raw = off }; } " ++
            "pub inline fn unwrap(self: @This()) u32 { return self.raw; } };",
        lineAt(result.source, 2),
    );
    try expectContains(result.source, "const ByteIndex = struct { raw: u8, pub inline fn is(idx: u8) bool { return (\nidx < 32); }");
}

test "contracts: requires, ensures and refines become a typechecked anchor on the brace line" {
    const src: [:0]const u8 =
        \\fn addmodRef(a: u256, b: u256, modulus: u256) u256 {
        \\    return @intCast((@as(u512, a) + b) % modulus);
        \\}
        \\
        \\pub inline fn addmodReduced(a: u256, b: u256, modulus: u256) u256
        \\    requires(a < modulus and b < modulus) // inputs are reduced
        \\    ensures(|r| r < modulus)
        \\    refines addmodRef
        \\{
        \\    const sum = @addWithOverflow(a, b);
        \\    const difference = @subWithOverflow(sum[0], modulus);
        \\    return if (sum[1] != 0 or difference[1] == 0) difference[0] else sum[0];
        \\}
        \\
        \\pub inline fn alignUp32(n: u32) u32 requires(n <= 0xFFFFFF) ensures(|r| r >= n and (r & 31) == 0) {
        \\    return (n + 31) & ~@as(u32, 31);
        \\}
        \\
        \\fn pick(comptime T: type, noalias p: *const T, fallback: T) !T
        \\    refines helpers.pickRef
        \\    requires(
        \\        @sizeOf(T) > 0 and
        \\        fallback == fallback,
        \\    )
        \\{
        \\    return p.*;
        \\}
        \\const helpers = @import("helpers.zig");
        \\
    ;
    const result = try lowerOk(src, &.{
        "const sum = @addWithOverflow", "const difference =", "return if (sum[1]", "return (n + 31)",
        "return p.*;",                  "const helpers =",
    });
    defer result.deinit(testing.allocator);
    const out = result.source;

    try testing.expectEqualStrings("pub inline fn addmodReduced(a: u256, b: u256, modulus: u256) u256 ", lineAt(out, 5));
    try testing.expectEqualStrings("", lineAt(out, 6));
    try testing.expectEqualStrings("", lineAt(out, 7));
    try testing.expectEqualStrings("", lineAt(out, 8));
    try testing.expectEqualStrings(
        "{ var _gz_never = false; _ = &_gz_never; if (_gz_never) { _ = @as(bool, a < modulus and b < modulus); " ++
            "{ var r: u256 = undefined; _ = &r; _ = @as(bool, r < modulus); } " ++
            "_ = @as(u256, addmodRef(a, b, modulus)); }",
        lineAt(out, 9),
    );
    try testing.expectEqualStrings(
        "pub inline fn alignUp32(n: u32) u32 { var _gz_never = false; _ = &_gz_never; if (_gz_never) { " ++
            "_ = @as(bool, n <= 0xFFFFFF); { var r: u32 = undefined; _ = &r; _ = @as(bool, r >= n and (r & 31) == 0); } }",
        lineAt(out, 15),
    );
    // `comptime`/`noalias` parameters are forwarded by name; `!T` binds the payload.
    try testing.expectEqualStrings(
        "{ var _gz_never = false; _ = &_gz_never; if (_gz_never) { _ = @as(T, helpers.pickRef(T, p, fallback) catch undefined); " ++
            "_ = @as(bool, @sizeOf ( T ) > 0 and fallback == fallback ,); }",
        lineAt(out, 25),
    );
}

test "contract keywords in ordinary positions are left alone" {
    // `requires(T)` directly after the parameter list is a return type call.
    const src: [:0]const u8 =
        \\fn requires(comptime T: type) type {
        \\    return T;
        \\}
        \\fn make(x: u8) requires(u8) {
        \\    return x;
        \\}
        \\fn run(x: u8) error{Bad}!struct { v: u8 } {
        \\    if (x == 0) return error.Bad;
        \\    return .{ .v = make(x) };
        \\}
        \\pub brand Depth = u16;
        \\
    ;
    const result = try lowerOk(src, &.{ "fn make(x: u8) requires(u8) {", "fn run(x: u8) error{Bad}!struct { v: u8 } {" });
    defer result.deinit(testing.allocator);
    try expectAbsent(result.source, "_gz_never");
}

test "spec fn lowers to inline fn" {
    const src: [:0]const u8 =
        \\spec fn specMask160(x: u256) u256 {
        \\    return x & ((@as(u256, 1) << 160) - 1);
        \\}
        \\pub spec inline fn specId(x: u8) u8 {
        \\    return x;
        \\}
        \\pub spec
        \\fn specNext(x: u8) u8 requires(x < 255) {
        \\    return x + 1;
        \\}
        \\
    ;
    const result = try lowerOk(src, &.{ "return x & ((", "return x;", "return x + 1;" });
    defer result.deinit(testing.allocator);
    try testing.expectEqualStrings("inline fn specMask160(x: u256) u256 {", lineAt(result.source, 1));
    try testing.expectEqualStrings("pub inline fn specId(x: u8) u8 {", lineAt(result.source, 4));
    try testing.expectEqualStrings("pub inline", lineAt(result.source, 7));
    try expectContains(lineAt(result.source, 8), "fn specNext(x: u8) u8 { var _gz_never = false;");
}

test "theorem lowers to a typechecked, never-executed test" {
    const src: [:0]const u8 =
        \\const ops = @import("ops.zig");
        \\
        \\theorem abs_two_comp_idempotent(x: u256) {
        \\    assert(ops.absTwoComp(ops.absTwoComp(x)) == ops.absTwoComp(x));
        \\}
        \\
        \\theorem span_equiv(
        \\    size: u32,
        \\    min_stack: u16,
        \\) {
        \\    requires(size > 0);
        \\    assume(min_stack <= 1024);
        \\    const span = ops.span(min_stack);
        \\    assert(
        \\        ops.fast(size, span) == ops.ref(size, min_stack),
        \\    );
        \\    std.debug.assert(size > 0);
        \\}
        \\const std = @import("std");
        \\
    ;
    const result = try lowerOk(src, &.{
        "ops.absTwoComp(ops.absTwoComp(x))", "size: u32,",     "size > 0",  "min_stack <= 1024",
        "const span =",                      "ops.fast(size,", "const std",
    });
    defer result.deinit(testing.allocator);
    const out = result.source;
    try testing.expectEqualStrings(
        "test \"guillotine theorem: abs_two_comp_idempotent\" { const _Thm = struct { fn check(x: u256) void {",
        lineAt(out, 3),
    );
    try testing.expectEqualStrings("    _ = @as(bool, ops.absTwoComp(ops.absTwoComp(x)) == ops.absTwoComp(x));", lineAt(out, 4));
    try testing.expectEqualStrings("} }; _ = &_Thm.check; }", lineAt(out, 5));
    try testing.expectEqualStrings("test \"guillotine theorem: span_equiv\" { const _Thm = struct { fn check(", lineAt(out, 7));
    try testing.expectEqualStrings(") void {", lineAt(out, 10));
    try testing.expectEqualStrings("    _ = @as(bool, size > 0);", lineAt(out, 11));
    try testing.expectEqualStrings("    _ = @as(bool, min_stack <= 1024);", lineAt(out, 12));
    try testing.expectEqualStrings("    _ = @as(bool, ", lineAt(out, 14));
    try testing.expectEqualStrings("    );", lineAt(out, 16));
    // A qualified `std.debug.assert` is not the theorem primitive.
    try testing.expectEqualStrings("    std.debug.assert(size > 0);", lineAt(out, 17));
}

test "malformed DSL is reported and left for the Zig parser" {
    const gpa = testing.allocator;
    const src: [:0]const u8 =
        \\const x = 1;
        \\pub opcode add(.ADD, .turbo) |a, b| => a + b;
        \\pub opcode sub(.SUB) { }
        \\pub brand Bad = u8 where off => off < 3;
        \\fn f(a: u8) u8 requires(a > 0);
        \\
    ;
    var diags: std.ArrayList(lower.Diagnostic) = .empty;
    defer diags.deinit(gpa);
    const result = try lower.lowerWithDiagnostics(gpa, src, false, &diags);
    defer result.deinit(gpa);
    try testing.expect(!result.owned);
    try testing.expectEqual(@as(usize, 4), diags.items.len);
    try testing.expectEqual(@as(usize, 2), diags.items[0].line);
    try expectContains(diags.items[0].message, "unknown handler flag");
    try testing.expectEqual(@as(usize, 3), diags.items[1].line);
    try expectContains(diags.items[1].message, ".raw");
    try testing.expectEqual(@as(usize, 4), diags.items[2].line);
    try expectContains(diags.items[2].message, "where (x) => predicate");
    try testing.expectEqual(@as(usize, 5), diags.items[3].line);
    try expectContains(diags.items[3].message, "function body");

    var report: std.Io.Writer.Allocating = .init(gpa);
    defer report.deinit();
    const problems = try checkSource(gpa, "bad.zig", src, &report.writer);
    try testing.expectEqual(@as(usize, 4), problems);
    try expectContains(report.written(), "bad.zig:2:23: error [dsl]: guillotine-dsl: unknown handler flag");
}

test "tigerstyle: every rule, exact positions" {
    const gpa = testing.allocator;
    const src: [:0]const u8 =
        \\const std = @import("std");
        \\fn a() void {
        \\    @panic("boom");
        \\}
        \\fn b(x: u8) u8 {
        \\    return switch (x) { 0 => 1, else => unreachable };
        \\}
        \\fn c(x: u8) void {
        \\    std.debug.assert(x > 0);
        \\    std.debug.print("{d}\n", .{x});
        \\}
        \\fn d() void {
        \\    fallible() catch {};
        \\    fallible() catch |_| {};
        \\    const p: ?u8 = optional() catch null;
        \\    const q: []const u8 = slice() catch &.{};
        \\    const r: u8 = byte() catch undefined;
        \\    _ = .{ p, q, r };
        \\}
        \\fn e() !void {
        \\    return error.NotImplemented;
        \\}
        \\
    ;
    const violations = try tigerstyle.check(gpa, src);
    defer gpa.free(violations);
    const expected = [_]struct { usize, usize, []const u8 }{
        .{ 3, 5, "panic" },
        .{ 6, 41, "unreachable" },
        .{ 9, 5, "std.debug.assert" },
        .{ 10, 5, "std.debug.print" },
        .{ 13, 22, "empty_catch" },
        .{ 14, 26, "empty_catch" },
        .{ 15, 37, "swallowed_catch" },
        .{ 16, 41, "swallowed_catch" },
        .{ 17, 32, "swallowed_catch" },
        .{ 21, 12, "not_implemented" },
    };
    try testing.expectEqual(expected.len, violations.len);
    for (expected, violations) |want, got| {
        try testing.expectEqual(want[0], got.line);
        try testing.expectEqual(want[1], got.col);
        try testing.expectEqualStrings(want[2], got.rule);
        try testing.expect(got.message.len > 0);
    }
}

test "tigerstyle: comments, strings, test blocks and @allow-tigerstyle are exempt" {
    const gpa = testing.allocator;
    const src: [:0]const u8 =
        \\const std = @import("std");
        \\// @panic("in a comment"); unreachable; std.debug.assert(false); catch {}
        \\/// doc: error.NotImplemented and catch null
        \\const text = "@panic(\"x\") unreachable std.debug.print catch {} error.NotImplemented";
        \\const multi =
        \\    \\unreachable; @panic("multiline"); catch undefined
        \\;
        \\const ch = '{';
        \\const @"unreachable" = 1;
        \\fn audited(x: u8) u8 {
        \\    if (x == 0) unreachable; // @allow-tigerstyle: guarded by the caller
        \\    std.debug.assert(x != 0); // @allow-tigerstyle
        \\    return fallible(x) catch |err| handle(err);
        \\}
        \\fn ok() !void {
        \\    fallible(1) catch |err| {
        \\        return err;
        \\    };
        \\    const names = error{ NotImplemented, Other };
        \\    _ = names;
        \\    return error.Other;
        \\}
        \\test {
        \\    unreachable;
        \\}
        \\test "named" {
        \\    if (true) { @panic("fine in tests"); }
        \\    std.debug.print("{s}\n", .{"x"});
        \\}
        \\test audited {
        \\    _ = audited(1) catch {};
        \\}
        \\test @"quoted name" {
        \\    return error.NotImplemented;
        \\}
        \\fn after_tests() void {
        \\    unreachable;
        \\}
        \\
    ;
    const violations = try tigerstyle.check(gpa, src);
    defer gpa.free(violations);
    try testing.expectEqual(@as(usize, 1), violations.len);
    try testing.expectEqual(@as(usize, 37), violations[0].line);
    try testing.expectEqual(@as(usize, 5), violations[0].col);
    try testing.expectEqualStrings("unreachable", violations[0].rule);
}

test "tigerstyle: strict marker detection" {
    try testing.expect(tigerstyle.isStrictEnabled("// @guillotine-strict\nconst a = 1;\n"));
    try testing.expect(tigerstyle.isStrictEnabled("//! doc\n\n    // @guillotine-strict\n"));
    try testing.expect(!tigerstyle.isStrictEnabled("const a = 1;\n"));
    // A marker quoted in a string, or past line 20, does not enable strict mode.
    try testing.expect(!tigerstyle.isStrictEnabled("const s = \"// @guillotine-strict\";\n"));
    try testing.expect(!tigerstyle.isStrictEnabled("const s =\n    \\\\// @guillotine-strict\n;\n"));
    try testing.expect(!tigerstyle.isStrictEnabled("\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n// @guillotine-strict\n"));
    try testing.expect(tigerstyle.isStrictEnabled("\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n// @guillotine-strict\n"));
}

test "strict mode: each violation fails AstGen on its own line" {
    const gpa = testing.allocator;
    const clean: [:0]const u8 =
        \\// @guillotine-strict
        \\const std = @import("std");
        \\pub fn ok(x: u8) !u8 {
        \\    if (x == 0) return error.Zero;
        \\    return x;
        \\}
        \\test "tests may panic" {
        \\    @panic("fine");
        \\}
        \\
    ;
    // A clean strict file is returned as-is.
    const clean_result = try maybeLower(gpa, clean, false, false);
    defer clean_result.deinit(gpa);
    try testing.expect(!clean_result.owned);

    const cases = [_]struct { stmt: []const u8, rule: []const u8 }{
        .{ .stmt = "    if (x == 0) @panic(\"zero\");", .rule = "panic" },
        .{ .stmt = "    if (x == 0) unreachable;", .rule = "unreachable" },
        .{ .stmt = "    std.debug.assert(x != 0);", .rule = "std.debug.assert" },
        .{ .stmt = "    std.debug.print(\"{d}\", .{x});", .rule = "std.debug.print" },
        .{ .stmt = "    fallible(x) catch {};", .rule = "empty_catch" },
        .{ .stmt = "    fallible(x) catch |_| {};", .rule = "empty_catch" },
        .{ .stmt = "    _ = maybe(x) catch null;", .rule = "swallowed_catch" },
        .{ .stmt = "    _ = bytes(x) catch &.{};", .rule = "swallowed_catch" },
        .{ .stmt = "    _ = byte(x) catch undefined;", .rule = "swallowed_catch" },
        .{ .stmt = "    if (x == 1) return error.NotImplemented;", .rule = "not_implemented" },
    };
    for (cases) |case| {
        const src = try std.fmt.allocPrintSentinel(gpa,
            \\// @guillotine-strict
            \\const std = @import("std");
            \\const fallible = std.fallible;
            \\const maybe = std.maybe;
            \\const bytes = std.bytes;
            \\const byte = std.byte;
            \\fn never_referenced(x: u8) !u8 {{
            \\    const y = x + 1;
            \\{s}
            \\    return y;
            \\}}
            \\
        , .{case.stmt}, 0);
        defer gpa.free(src);

        const result = try maybeLower(gpa, src, false, false);
        defer result.deinit(gpa);
        try testing.expect(result.owned);
        try testing.expectEqual(std.mem.countScalar(u8, src, '\n'), std.mem.countScalar(u8, result.source, '\n'));
        try testing.expectEqualStrings("    return y;", lineAt(result.source, 10));

        const needle = try std.fmt.allocPrint(gpa, "@compileError(\"guillotine-strict [{s}]: ", .{case.rule});
        defer gpa.free(needle);
        try expectContains(lineAt(result.source, 9), needle);

        const message = try std.fmt.allocPrint(gpa, "guillotine-strict [{s}]: ", .{case.rule});
        defer gpa.free(message);
        // Stock Zig already rejects `catch |_|` on the same line, before the tripwire.
        const stock = std.mem.find(u8, case.stmt, "|_|") != null;
        try expectZirError(result.source, 9, if (stock) "discard of error capture" else message);
    }
}

test "strict mode: force_strict, allow lines and DSL bodies" {
    const gpa = testing.allocator;
    const src: [:0]const u8 = prelude ++
        \\pub opcode invalid(.INVALID) || -> void {
        \\    if (helpers.debug) unreachable; // @allow-tigerstyle: debug builds only
        \\    @panic("invalid opcode");
        \\}
        \\
    ;
    // Not strict: lowers cleanly and keeps the user's @panic.
    const relaxed = try lowerOk(src, &.{"@panic(\"invalid opcode\");"});
    defer relaxed.deinit(gpa);

    const strict = try maybeLower(gpa, src, false, true);
    defer strict.deinit(gpa);
    try testing.expect(strict.owned);
    try testing.expectEqual(std.mem.countScalar(u8, src, '\n'), std.mem.countScalar(u8, strict.source, '\n'));
    try expectContains(lineAt(strict.source, 9), "    if (helpers.debug) unreachable; // @allow-tigerstyle");
    try expectContains(lineAt(strict.source, 10), "    @compileError(\"guillotine-strict [panic]: @panic is forbidden; return an error instead\")(");
    try expectZirError(strict.source, 10, "guillotine-strict [panic]: @panic is forbidden");
    // The body ends in @panic, so no unreachable `return N.next(...)` follows it.
    try testing.expectEqualStrings("}", lineAt(relaxed.source, 11));

    // force_strict on a pure Zig file with no violations is still a pass-through.
    const pure: [:0]const u8 = "pub fn id(x: u8) u8 {\n    return x;\n}\n";
    const pure_result = try maybeLower(gpa, pure, false, true);
    defer pure_result.deinit(gpa);
    try testing.expect(!pure_result.owned);
}

test "dsl-check report format" {
    const gpa = testing.allocator;
    var report: std.Io.Writer.Allocating = .init(gpa);
    defer report.deinit();

    const bad: [:0]const u8 = prelude ++
        \\pub opcode stop(.STOP) || -> void {
        \\    @panic("nope");
        \\}
        \\fn broken( void {}
        \\
    ;
    const problems = try checkSource(gpa, "src/handlers.zig", bad, &report.writer);
    try testing.expect(problems >= 2);
    try expectContains(report.written(), "src/handlers.zig:9:5: error [panic]: @panic is forbidden; return an error instead\n");
    try expectContains(report.written(), "src/handlers.zig:11:");
    try expectContains(report.written(), ": error [syntax]: ");

    var clean_report: std.Io.Writer.Allocating = .init(gpa);
    defer clean_report.deinit();
    const good: [:0]const u8 = prelude ++
        \\pub opcode add(.ADD) |a, b| => a +% b;
        \\pub brand GasCost = u64;
        \\
    ;
    try testing.expectEqual(@as(usize, 0), try checkSource(gpa, "good.zig", good, &clean_report.writer));
    try testing.expectEqualStrings("", clean_report.written());
}

test "dsl-check rejects an empty source selection even alongside a valid directory" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "docs");
    try tmp.dir.writeFile(io, .{ .sub_path = "docs/notes.txt", .data = "not Zig" });
    try tmp.dir.writeFile(io, .{ .sub_path = "ok.zig", .data = "pub brand GasCost = u64;\n" });
    const root = try std.fs.path.join(gpa, &.{ ".zig-cache", "tmp", &tmp.sub_path });
    defer gpa.free(root);
    const docs = try std.fs.path.join(gpa, &.{ root, "docs" });
    defer gpa.free(docs);
    var report: std.Io.Writer.Allocating = .init(gpa);
    defer report.deinit();
    try testing.expectEqual(@as(u8, 0), try dslCheck(gpa, io, &.{root}, &report.writer));
    try testing.expectEqual(@as(u8, 1), try dslCheck(gpa, io, &.{ root, docs }, &report.writer));
    try expectContains(report.written(), "docs: error [input]: no .zig files");
}

test "dsl-check walks directories and returns the exit code" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "nested/deeper");
    try tmp.dir.writeFile(io, .{ .sub_path = "nested/clean.zig", .data = "pub brand GasCost = u64;\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "nested/notes.txt", .data = "@panic(\"not zig\")\n" });

    const root = try std.fs.path.join(gpa, &.{ ".zig-cache", "tmp", &tmp.sub_path, "nested" });
    defer gpa.free(root);
    var report: std.Io.Writer.Allocating = .init(gpa);
    defer report.deinit();
    try testing.expectEqual(@as(u8, 0), try dslCheck(gpa, io, &.{root}, &report.writer));
    try testing.expectEqualStrings("", report.written());

    try tmp.dir.writeFile(io, .{ .sub_path = "nested/deeper/bad.zig", .data = "fn f() void {\n    unreachable;\n}\n" });
    try testing.expectEqual(@as(u8, 1), try dslCheck(gpa, io, &.{root}, &report.writer));
    try expectContains(report.written(), "bad.zig:2:5: error [unreachable]: ");

    const clean_file = try std.fs.path.join(gpa, &.{ root, "clean.zig" });
    defer gpa.free(clean_file);
    try testing.expectEqual(@as(u8, 0), try dslCheck(gpa, io, &.{clean_file}, &report.writer));
    const missing = try std.fs.path.join(gpa, &.{ root, "missing.zig" });
    defer gpa.free(missing);
    try testing.expectEqual(@as(u8, 1), try dslCheck(gpa, io, &.{missing}, &report.writer));
    try expectContains(report.written(), "missing.zig: error [io]: ");
    try testing.expectEqual(@as(u8, 1), try dslCheck(gpa, io, &.{}, &report.writer));
}

test {
    _ = lower;
    _ = tigerstyle;
    _ = smt_verify;
}
