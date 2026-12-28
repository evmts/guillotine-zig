//! Runs every example in `doc/guillotine-dsl.md`.
//!
//! The word after `zig` on an opening fence says what must happen to the block.
//! A block with an unknown word fails the suite.

const std = @import("std");
const guillotine = @import("guillotine");
const testing = std.testing;

const guide = @embedFile("guide");

/// Returns a copy of `text` with the terminator the tokenizer needs.
fn terminated(text: []const u8) ![:0]u8 {
    const copy = try testing.allocator.allocSentinel(u8, text.len, 0);
    @memcpy(copy, text);
    return copy;
}

const Block = struct { tag: []const u8, body: []const u8 };

/// Returns the next fenced block of `rest` and advances past it.
fn nextBlock(rest: *[]const u8) ?Block {
    const open = std.mem.find(u8, rest.*, "\n```") orelse return null;
    const after = rest.*[open + "\n```".len ..];
    const line_end = std.mem.findScalar(u8, after, '\n') orelse return null;
    const body = after[line_end + 1 ..];
    const close = std.mem.find(u8, body, "\n```\n") orelse return null;
    rest.* = body[close + "\n```".len ..];
    return .{ .tag = after[0..line_end], .body = body[0 .. close + 1] };
}

fn blockAfter(rest: *[]const u8, tag: []const u8) !Block {
    const block = nextBlock(rest) orelse return error.MissingBlock;
    try testing.expectEqualStrings(tag, block.tag);
    return block;
}

fn checkReport(name: []const u8, body: []const u8, expected: []const u8) !void {
    const gpa = testing.allocator;
    const source = try terminated(body);
    defer gpa.free(source);
    var report: std.Io.Writer.Allocating = .init(gpa);
    defer report.deinit();
    const problems = try guillotine.checkSource(gpa, name, source, &report.writer);
    try testing.expectEqualStrings(expected, report.written());
    try testing.expectEqual(std.mem.countScalar(u8, expected, '\n'), problems);
}

/// Lowers `source` and fails when the result is not valid Zig.
fn lowerValid(source: [:0]const u8) !guillotine.lower.LowerResult {
    const gpa = testing.allocator;
    const result = try guillotine.maybeLower(gpa, source, false, false);
    errdefer result.deinit(gpa);
    try testing.expect(!try hasCompileErrors(result.source));
    try testing.expectEqual(std.mem.countScalar(u8, source, '\n'), std.mem.countScalar(u8, result.source, '\n'));
    return result;
}

fn hasCompileErrors(source: [:0]const u8) !bool {
    const gpa = testing.allocator;
    var tree = try std.zig.Ast.parse(gpa, source, .{});
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) return true;
    var zir = try std.zig.AstGen.generate(gpa, tree);
    defer zir.deinit(gpa);
    return zir.hasCompileErrors();
}

/// Joins the words of `text` with single spaces.
fn squeeze(gpa: std.mem.Allocator, text: []const u8) ![]u8 {
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(gpa);
    var words = std.mem.tokenizeAny(u8, text, " \n");
    while (words.next()) |word| {
        if (out.items.len != 0) try out.append(gpa, ' ');
        try out.appendSlice(gpa, word);
    }
    return out.toOwnedSlice(gpa);
}

const Status = guillotine.smt_verify.ObligationStatus;

/// Verifies `body` through the command, then checks each obligation's status.
fn verify(body: []const u8, want: Status) !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "example.zig", .data = body });
    const path = try std.fs.path.join(gpa, &.{ ".zig-cache", "tmp", &tmp.sub_path, "example.zig" });
    defer gpa.free(path);
    const code = try guillotine.cmdVerify(gpa, io, &.{ "--solver", "z3", path });
    try testing.expectEqual(@as(u8, if (want == .proved) 0 else 1), code);

    const source = try terminated(body);
    defer gpa.free(source);
    var summary = try guillotine.smt_verify.verifySource(gpa, io, "example.zig", source, .{ .solver = "z3" });
    defer summary.deinit(gpa);
    try testing.expect(summary.results.len > 0);
    var matching: usize = 0;
    for (summary.results) |result| {
        if (result.status == want) matching += 1 else try testing.expectEqual(Status.proved, result.status);
    }
    try testing.expect(matching > 0);
}

test "guide: every example does what the page says" {
    const gpa = testing.allocator;
    var rest: []const u8 = guide;
    var ran: usize = 0;
    while (nextBlock(&rest)) |block| {
        if (std.mem.eql(u8, block.tag, "sh")) {
            try testing.expectEqualStrings("zig build test-guillotine-dsl\n", block.body);
            continue;
        }
        ran += 1;
        if (std.mem.eql(u8, block.tag, "zig rejected")) {
            const output = try blockAfter(&rest, "text");
            try checkReport("half.zig", block.body, output.body);
        } else if (std.mem.eql(u8, block.tag, "zig accepted")) {
            try checkReport("example.zig", block.body, "");
            const source = try terminated(block.body);
            defer gpa.free(source);
            const lowered = try lowerValid(source);
            lowered.deinit(gpa);
        } else if (std.mem.eql(u8, block.tag, "zig expand")) {
            const shown = try blockAfter(&rest, "zig lowered");
            const source = try terminated(block.body);
            defer gpa.free(source);
            const lowered = try lowerValid(source);
            defer lowered.deinit(gpa);
            const got = try squeeze(gpa, lowered.source);
            defer gpa.free(got);
            const want = try squeeze(gpa, shown.body);
            defer gpa.free(want);
            try testing.expectEqualStrings(want, got);
        } else if (std.mem.eql(u8, block.tag, "zig proved")) {
            try verify(block.body, .proved);
        } else if (std.mem.eql(u8, block.tag, "zig failed")) {
            try verify(block.body, .failed);
        } else if (std.mem.eql(u8, block.tag, "zig vacuous")) {
            try verify(block.body, .vacuous);
        } else {
            std.debug.print("unknown fence tag: {s}\n", .{block.tag});
            return error.UnknownFence;
        }
    }
    try testing.expectEqual(@as(usize, 7), ran);
}

test "guide: rule names" {
    const source =
        \\fn a() void {
        \\    @panic("a");
        \\}
        \\fn b() void {
        \\    std.debug.print("b", .{});
        \\}
        \\fn c() void {
        \\    use(read() catch null);
        \\}
        \\fn d() !void {
        \\    return error.NotImplemented;
        \\}
        \\
    ;
    const found = try guillotine.tigerstyle.check(testing.allocator, source);
    defer testing.allocator.free(found);
    const rules = [_][]const u8{ "panic", "std.debug.print", "swallowed_catch", "not_implemented" };
    try testing.expectEqual(rules.len, found.len);
    for (rules, found) |rule, violation| {
        try testing.expectEqualStrings(rule, violation.rule);
        try testing.expect(std.mem.find(u8, guide, violation.rule) != null);
    }
}

test "guide: strict mode is opt-in and turns a violation into a compile error" {
    const gpa = testing.allocator;
    const body = "fn f() void {\n    unreachable;\n}\n";
    const plain = try guillotine.maybeLower(gpa, body, false, false);
    try testing.expect(!plain.owned);
    const strict = try guillotine.maybeLower(gpa, "// @guillotine-strict\n" ++ body, false, false);
    defer strict.deinit(gpa);
    try testing.expect(strict.owned);
    try testing.expect(try hasCompileErrors(strict.source));
}

test "guide: contracts are not evaluated at run time" {
    const gpa = testing.allocator;
    const lowered = try guillotine.maybeLower(gpa, "fn f(x: u8) u8 requires(x > 1) {\n    return x;\n}\n", false, false);
    defer lowered.deinit(gpa);
    try testing.expect(std.mem.find(u8, lowered.source, "if (_gz_never) { _ = @as(bool, x > 1); }") != null);
}
