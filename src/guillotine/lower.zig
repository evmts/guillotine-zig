//! Line-preserving lowerer from Guillotine DSL to plain Zig 0.17.1.
//!
//! The lowerer walks `std.zig.Tokenizer` output and copies the source through
//! verbatim, except at DSL constructs. Every edit keeps its newlines in place,
//! so `count('\n', out) == count('\n', source)` and every user expression
//! stays on its original line. Generated text never contains a newline.
//!
//! Constructs (all contextual; each start pattern is a syntax error in Zig):
//!   [pub] opcode name(.OP [, .raw | .outlined | .no_trace]) ...
//!   [pub] fusion name(.OP [, .raw | .outlined | .no_trace]) ...
//!   [pub] brand Name = Base [where (x) => pred];
//!   [pub] spec [inline] fn ...
//!   fn ... Ret requires(P) ensures(|r| Q) refines target { ... }
//!   theorem name(params) { ... }
//!
//! Two deliberate departures from the spec text, both proven on Zig 0.17.1:
//!   * Contract anchors use a runtime-false branch (`var _gz_never = false`),
//!     because Sema never analyzes the body of `if (false) { ... }`.
//!   * A strict violation lowers to `@compileError("...")(@"...")`. The
//!     undeclared `@"..."` identifier fails in AstGen, so `zig ast-check` and
//!     unreferenced functions fail too; a bare `@compileError` only fails
//!     when Sema reaches it.

const std = @import("std");
const project = @import("project.zig");
const tigerstyle = @import("tigerstyle.zig");
const Token = std.zig.Token;
const Allocator = std.mem.Allocator;

pub const LowerResult = struct {
    source: [:0]const u8,
    /// True when `source` was allocated by the lowerer and the caller must free it.
    owned: bool,

    pub fn deinit(result: LowerResult, gpa: Allocator) void {
        if (result.owned) gpa.free(result.source);
    }
};

/// A malformed DSL declaration. The declaration is left untouched in the
/// output, so the Zig parser also reports a syntax error on the same line.
pub const Diagnostic = struct {
    line: usize,
    col: usize,
    /// Static string.
    message: []const u8,
};

const dsl_words = [_][]const u8{
    "opcode",  "fusion",  "brand",   "theorem", "spec",
    "requires", "ensures", "refines",
};

/// Lowers `source` when it uses the DSL or strict mode. Pure Zig returns the
/// input slice with `owned == false` and performs no allocation.
pub fn maybeLower(gpa: Allocator, source: [:0]const u8, is_zon: bool, force_strict: bool) !LowerResult {
    if (is_zon) return .{ .source = source, .owned = false };
    if (!force_strict and !needsLowering(source)) return .{ .source = source, .owned = false };
    return lowerWithDiagnostics(gpa, source, force_strict, null);
}

/// True when the file opts into strict mode or contains a DSL construct.
/// Allocation-free; `zig fmt` uses it to leave DSL files alone.
pub fn needsLowering(source: [:0]const u8) bool {
    return tigerstyle.isStrictEnabled(source) or containsDsl(source);
}

/// True when the token stream contains the start of a DSL construct.
pub fn containsDsl(source: [:0]const u8) bool {
    const mentioned = for (dsl_words) |word| {
        if (std.mem.find(u8, source, word) != null) break true;
    } else false;
    if (!mentioned and !project.mentioned(source)) return false;

    var tokenizer = std.zig.Tokenizer.init(source);
    var prev: Token.Tag = .eof;
    var a = tokenizer.next();
    var b = if (a.tag == .eof) a else tokenizer.next();
    var c = if (b.tag == .eof) b else tokenizer.next();
    while (a.tag != .eof) {
        if (a.tag == .identifier and prev != .period) {
            const text = source[a.loc.start..a.loc.end];
            const after_type = prev == .identifier or prev == .r_paren or prev == .r_brace;
            if (eql(text, "opcode") or eql(text, "fusion") or eql(text, "theorem")) {
                if (b.tag == .identifier and c.tag == .l_paren) return true;
            } else if (eql(text, "brand") or project.isTypeForm(text)) {
                if (b.tag == .identifier and c.tag == .equal) return true;
            } else if (eql(text, "spec")) {
                if (b.tag == .keyword_fn or b.tag == .keyword_inline) return true;
            } else if (eql(text, "requires") or eql(text, "ensures")) {
                if (after_type and b.tag == .l_paren) return true;
            } else if (eql(text, "refines")) {
                if (after_type and (b.tag == .identifier or b.tag == .builtin)) return true;
            }
        }
        prev = a.tag;
        a = b;
        b = c;
        if (c.tag != .eof) c = tokenizer.next();
    }
    return false;
}

/// Lowers unconditionally and reports malformed DSL declarations to `diags`
/// (appended with `gpa`). Returns the input slice unowned when nothing changed.
pub fn lowerWithDiagnostics(
    gpa: Allocator,
    source: [:0]const u8,
    force_strict: bool,
    diags: ?*std.ArrayList(Diagnostic),
) !LowerResult {
    var current: [:0]const u8 = source;
    var current_owned = false;
    errdefer if (current_owned) gpa.free(current);

    if (force_strict or tigerstyle.isStrictEnabled(source)) {
        const findings = try tigerstyle.scan(gpa, source);
        defer gpa.free(findings);
        if (findings.len > 0) {
            current = try rejectViolations(gpa, source, findings);
            current_owned = true;
        }
    }

    // Type plugins emit the fork's existing DSL. Both AstGen and SMT use
    // the same expansion. Diagnostic line numbers remain stable.
    const expanded = try project.expand(gpa, current);
    if (expanded.changes.len != 0) {
        // Take ownership of the expanded buffer. The line map is unchanged.
        gpa.free(expanded.changes);
        if (current_owned) gpa.free(current);
        current = expanded.source;
        current_owned = true;
    }
    if (try lowerDsl(gpa, current, diags)) |lowered| {
        if (current_owned) gpa.free(current);
        current_owned = false;
        return .{ .source = lowered, .owned = true };
    }
    return .{ .source = current, .owned = current_owned };
}

/// Replaces each offending construct with an expression that fails to compile
/// on the same line.
fn rejectViolations(gpa: Allocator, source: [:0]const u8, findings: []const tigerstyle.Finding) ![:0]u8 {
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(gpa);
    var pos: usize = 0;
    for (findings) |f| {
        try out.appendSlice(gpa, source[pos..f.start]);
        if (f.statement) try out.append(gpa, ' ');
        try out.print(gpa, "@compileError(\"guillotine-strict [{s}]: {s}\")(@\"guillotine-strict [{s}]: {s}\")", .{
            f.violation.rule, f.violation.message, f.violation.rule, f.violation.message,
        });
        if (f.statement) try out.appendSlice(gpa, "; ");
        pos = f.end;
    }
    try out.appendSlice(gpa, source[pos..]);
    return out.toOwnedSliceSentinel(gpa, 0);
}

fn eql(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

const Tok = struct { tag: Token.Tag, start: usize, end: usize };

/// A deferred edit at a later token, used to close a rewritten construct
/// (`halt .x` needs `)` after `x`). Edits nest, so the list is a stack.
const Pending = struct {
    tok: usize,
    kind: enum { before, after, replace },
    text: []const u8,
};

const Handler = struct {
    /// Opcode tag without the leading dot.
    op: []const u8,
    mode: enum { value, void_, raw },
};

const Ctx = union(enum) {
    plain,
    theorem,
    handler: Handler,
};

const signature = "(self: *FrameType, cursor: [*]const Dispatch.Item, sp: [*]WordType, gas: FrameType.GasType, " ++
    "t0: u64, t1: u64, t2: u64, t3: u64) callconv(handler_abi.handler_cc) handler_abi.ExitCode { ";
const stack_init = "N.StackView.init(sp, t0, t1, t2, t3)";

fn lowerDsl(gpa: Allocator, source: [:0]const u8, diags: ?*std.ArrayList(Diagnostic)) !?[:0]u8 {
    var arena_state: std.heap.ArenaAllocator = .init(gpa);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var toks: std.ArrayList(Tok) = .empty;
    var tokenizer = std.zig.Tokenizer.init(source);
    while (true) {
        const t = tokenizer.next();
        if (t.tag == .eof) break;
        try toks.append(arena, .{ .tag = t.tag, .start = t.loc.start, .end = t.loc.end });
    }

    var l: Lowerer = .{ .gpa = gpa, .arena = arena, .src = source, .toks = toks.items, .diags = diags };
    defer l.out.deinit(gpa);
    try l.run(l.toks.len, .plain);
    if (!l.changed) return null;
    try l.copyTo(source.len);
    return try l.out.toOwnedSliceSentinel(gpa, 0);
}

const Lowerer = struct {
    gpa: Allocator,
    arena: Allocator,
    src: [:0]const u8,
    toks: []const Tok,
    diags: ?*std.ArrayList(Diagnostic),
    out: std.ArrayList(u8) = .empty,
    /// Source bytes before `pos` are already copied or dropped.
    pos: usize = 0,
    /// Next token to dispatch.
    i: usize = 0,
    pending: std.ArrayList(Pending) = .empty,
    changed: bool = false,

    const Error = Allocator.Error;

    // ---- token helpers -------------------------------------------------

    fn tag(l: *const Lowerer, i: usize) Token.Tag {
        return if (i < l.toks.len) l.toks[i].tag else .eof;
    }

    fn prevTag(l: *const Lowerer, i: usize) Token.Tag {
        return if (i == 0) .eof else l.toks[i - 1].tag;
    }

    fn text(l: *const Lowerer, i: usize) []const u8 {
        return l.src[l.toks[i].start..l.toks[i].end];
    }

    fn isIdent(l: *const Lowerer, i: usize, name: []const u8) bool {
        return l.tag(i) == .identifier and eql(l.text(i), name);
    }

    /// Index of the bracket that closes the `(`, `[` or `{` at `open`.
    fn matchClose(l: *const Lowerer, open: usize) ?usize {
        var depth: usize = 0;
        var j = open;
        while (j < l.toks.len) : (j += 1) {
            switch (l.toks[j].tag) {
                .l_paren, .l_brace, .l_bracket => depth += 1,
                .r_paren, .r_brace, .r_bracket => {
                    if (depth == 0) return null;
                    depth -= 1;
                    if (depth == 0) return j;
                },
                else => {},
            }
        }
        return null;
    }

    /// Index of the `;` that ends the expression starting at `from`. With
    /// `loose`, a top-level `else` or `,` also ends it.
    fn exprEnd(l: *const Lowerer, from: usize, loose: bool) ?usize {
        var j = from;
        while (j < l.toks.len) : (j += 1) {
            switch (l.toks[j].tag) {
                .l_paren, .l_brace, .l_bracket => j = l.matchClose(j) orelse return null,
                .r_paren, .r_brace, .r_bracket => return null,
                .semicolon => return j,
                .keyword_else, .comma => if (loose) return j,
                else => {},
            }
        }
        return null;
    }

    /// Source text of tokens `[a, b)` on one line: verbatim when it has no
    /// newline, otherwise its tokens joined by spaces (comments dropped).
    fn flat(l: *Lowerer, a: usize, b: usize) Error![]const u8 {
        if (a >= b) return "";
        const slice = l.src[l.toks[a].start..l.toks[b - 1].end];
        if (std.mem.findScalar(u8, slice, '\n') == null) return slice;
        var buf: std.ArrayList(u8) = .empty;
        for (a..b) |k| {
            switch (l.toks[k].tag) {
                .doc_comment, .container_doc_comment => continue,
                else => {},
            }
            if (buf.items.len > 0) try buf.append(l.arena, ' ');
            try buf.appendSlice(l.arena, l.text(k));
        }
        return buf.items;
    }

    // ---- output helpers ------------------------------------------------

    fn copyTo(l: *Lowerer, p: usize) Error!void {
        if (p > l.pos) {
            try l.out.appendSlice(l.gpa, l.src[l.pos..p]);
            l.pos = p;
        }
    }

    fn emit(l: *Lowerer, s: []const u8) Error!void {
        try l.out.appendSlice(l.gpa, s);
        l.changed = true;
    }

    fn print(l: *Lowerer, comptime fmt: []const u8, args: anytype) Error!void {
        try l.out.print(l.gpa, fmt, args);
        l.changed = true;
    }

    /// Drops source up to `p` and keeps only its newlines.
    fn skipTo(l: *Lowerer, p: usize) Error!void {
        if (p <= l.pos) return;
        for (l.src[l.pos..p]) |ch| {
            if (ch == '\n') try l.out.append(l.gpa, '\n');
        }
        l.pos = p;
        l.changed = true;
    }

    fn fail(l: *Lowerer, tok: usize, message: []const u8) Error!bool {
        const diags = l.diags orelse return false;
        const offset = if (tok < l.toks.len) l.toks[tok].start else l.src.len;
        var line: usize = 1;
        var line_start: usize = 0;
        for (l.src[0..offset], 0..) |ch, k| {
            if (ch == '\n') {
                line += 1;
                line_start = k + 1;
            }
        }
        try diags.append(l.gpa, .{ .line = line, .col = offset - line_start + 1, .message = message });
        return false;
    }

    fn push(l: *Lowerer, tok: usize, kind: @FieldType(Pending, "kind"), s: []const u8) Error!void {
        try l.pending.append(l.arena, .{ .tok = tok, .kind = kind, .text = s });
    }

    /// Applies deferred edits registered for token `i`. Returns true when the
    /// token was consumed by an edit.
    fn applyPending(l: *Lowerer, i: usize) Error!bool {
        var consumed = false;
        while (l.pending.items.len > 0 and l.pending.items[l.pending.items.len - 1].tok == i) {
            const p = l.pending.pop().?;
            switch (p.kind) {
                .before => {
                    try l.copyTo(l.toks[i].start);
                    try l.emit(p.text);
                },
                .after => {
                    try l.copyTo(l.toks[i].end);
                    try l.emit(p.text);
                    consumed = true;
                },
                .replace => {
                    try l.copyTo(l.toks[i].start);
                    try l.emit(p.text);
                    l.pos = l.toks[i].end;
                    consumed = true;
                },
            }
        }
        return consumed;
    }

    // ---- dispatch ------------------------------------------------------

    /// Dispatches tokens `[l.i, end)`.
    fn run(l: *Lowerer, end: usize, ctx: Ctx) Error!void {
        while (l.i < end) {
            const i = l.i;
            if (try l.applyPending(i)) {
                l.i = i + 1;
                continue;
            }
            switch (l.toks[i].tag) {
                .identifier => if (try l.identifier(i, end, ctx)) continue,
                .keyword_fn => {
                    try l.function(i, ctx);
                    continue;
                },
                .keyword_return => switch (ctx) {
                    .handler => |h| switch (h.mode) {
                        .value => {
                            try l.copyTo(l.toks[i].start);
                            try l.emit("break :_op_blk");
                            l.pos = l.toks[i].end;
                        },
                        .void_ => if (l.tag(i + 1) == .semicolon) {
                            try l.copyTo(l.toks[i].start);
                            try l.print("return N.next(self, .{s}, cursor, s, _gas)", .{h.op});
                            l.pos = l.toks[i].end;
                        },
                        .raw => {},
                    },
                    else => {},
                },
                else => {},
            }
            l.i = i + 1;
        }
    }

    /// Returns true when it advanced `l.i` itself.
    fn identifier(l: *Lowerer, i: usize, end: usize, ctx: Ctx) Error!bool {
        const prev = l.prevTag(i);
        if (prev == .period or prev == .keyword_fn) return false;
        const t = l.text(i);

        if (eql(t, "opcode") or eql(t, "fusion")) {
            if (l.tag(i + 1) == .identifier and l.tag(i + 2) == .l_paren) {
                return l.handlerDecl(i, eql(t, "fusion"));
            }
        } else if (eql(t, "brand")) {
            if (l.tag(i + 1) == .identifier and l.tag(i + 2) == .equal) return l.brandDecl(i);
        } else if (eql(t, "theorem")) {
            if (l.tag(i + 1) == .identifier and l.tag(i + 2) == .l_paren) return l.theoremDecl(i);
        } else if (eql(t, "spec")) {
            if (l.tag(i + 1) == .keyword_fn) {
                try l.copyTo(l.toks[i].start);
                try l.emit("inline");
                l.pos = l.toks[i].end;
            } else if (l.tag(i + 1) == .keyword_inline and l.tag(i + 2) == .keyword_fn) {
                try l.copyTo(l.toks[i].start);
                try l.skipTo(l.toks[i + 1].start);
            }
            return false;
        }

        switch (ctx) {
            .plain => {},
            .theorem => {
                if ((eql(t, "assert") or eql(t, "assume") or eql(t, "requires")) and l.tag(i + 1) == .l_paren) {
                    const rp = l.matchClose(i + 1) orelse return false;
                    if (rp >= end) return false;
                    // The user's `(...)` becomes the builtin's argument list,
                    // so a trailing comma stays legal.
                    try l.copyTo(l.toks[i].start);
                    try l.emit("_ = @as(bool, ");
                    l.pos = l.toks[i + 1].end;
                    l.i = i + 2;
                    return true;
                }
            },
            .handler => |h| switch (l.primitiveAt(i)) {
                .none => {},
                .charge_gas => {
                    const rp = l.matchClose(i + 1) orelse return false;
                    if (rp + 1 >= end or l.tag(rp + 1) != .semicolon) return false;
                    try l.copyTo(l.toks[i].start);
                    try l.emit("if (comptime !FrameType.gas_checks_disabled) { _gas = verified_ops.chargeGasChecked(FrameType.GasType, _gas, ");
                    l.pos = l.toks[i + 1].end;
                    try l.push(rp + 1, .replace, "; }");
                    try l.push(rp, .replace, try std.fmt.allocPrint(
                        l.arena,
                        ") orelse {{ @branchHint(.unlikely); return N.exit(self, .{s}, s, _gas, .out_of_gas); }}",
                        .{h.op},
                    ));
                    l.i = i + 2;
                    return true;
                },
                .halt => {
                    if (i + 2 >= end) return false;
                    try l.copyTo(l.toks[i].start);
                    try l.print("return N.exit(self, .{s}, s, _gas, ", .{h.op});
                    try l.skipTo(l.toks[i + 1].start);
                    try l.push(i + 2, .after, ")");
                },
                .jump => {
                    const term = l.exprEnd(i + 1, true) orelse return false;
                    if (term >= end) return false;
                    try l.copyTo(l.toks[i].start);
                    try l.print("return N.jump(self, .{s}, ", .{h.op});
                    try l.skipTo(l.toks[i + 1].start);
                    try l.push(term - 1, .after, ", s, _gas)");
                },
                .tailcall => {
                    const term = l.exprEnd(i + 1, true) orelse return false;
                    if (term >= end) return false;
                    try l.copyTo(l.toks[i].start);
                    try l.emit("return @call(handler_abi.tail_mod, N.outlined(");
                    try l.skipTo(l.toks[i + 1].start);
                    try l.push(term - 1, .after, "), .{ self, cursor, sp, _gas, t0, t1, t2, t3 })");
                },
            },
        }
        return false;
    }

    const Primitive = enum { none, charge_gas, halt, jump, tailcall };

    fn primitiveAt(l: *const Lowerer, i: usize) Primitive {
        if (l.tag(i) != .identifier) return .none;
        const prev = l.prevTag(i);
        if (prev == .period or prev == .keyword_fn) return .none;
        const t = l.text(i);
        const next = l.tag(i + 1);
        if (eql(t, "charge_gas")) return if (next == .l_paren) .charge_gas else .none;
        if (eql(t, "halt")) return if (next == .period and l.tag(i + 2) == .identifier) .halt else .none;
        const is_jump = eql(t, "jump");
        if (is_jump or eql(t, "tailcall")) {
            // `jump(x)` stays a call and `jump.x` a field access.
            return switch (next) {
                .identifier, .builtin, .number_literal, .keyword_if, .keyword_switch, .keyword_try => if (is_jump) .jump else .tailcall,
                else => .none,
            };
        }
        return .none;
    }

    // ---- opcode / fusion -----------------------------------------------

    const Param = struct {
        name: []const u8,
        kind: enum { word, imm, limbs },
        ty: []const u8,
    };

    fn handlerDecl(l: *Lowerer, i: usize, is_fusion: bool) Error!bool {
        const name = i + 1;
        const lp = i + 2;
        const rp = l.matchClose(lp) orelse return l.fail(lp, "guillotine-dsl: unterminated '(' in handler declaration");
        if (l.tag(lp + 1) != .period or l.tag(lp + 2) != .identifier) {
            return l.fail(lp + 1, "guillotine-dsl: expected an opcode tag such as '.ADD'");
        }
        const op = l.text(lp + 2);
        var raw = false;
        var outlined = false;
        var no_trace = false;
        var j = lp + 3;
        while (j < rp) : (j += 3) {
            if (l.tag(j) == .comma and j + 1 == rp) break; // trailing comma
            if (l.tag(j) != .comma or l.tag(j + 1) != .period or l.tag(j + 2) != .identifier or j + 2 >= rp) {
                return l.fail(j, "guillotine-dsl: expected ', .raw', ', .outlined' or ', .no_trace'");
            }
            const flag = l.text(j + 2);
            if (eql(flag, "raw")) {
                raw = true;
            } else if (eql(flag, "outlined")) {
                outlined = true;
            } else if (eql(flag, "no_trace")) {
                no_trace = true;
            } else return l.fail(j + 2, "guillotine-dsl: unknown handler flag; expected .raw, .outlined or .no_trace");
        }
        const traced = !outlined and !no_trace;

        // Parameters: `||`, `|a, b|`, `|imm: u64, top|`, `|limbs: Limbs|`.
        var params: std.ArrayList(Param) = .empty;
        var has_pipes = false;
        j = rp + 1;
        if (l.tag(j) == .pipe_pipe) {
            has_pipes = true;
            j += 1;
        } else if (l.tag(j) == .pipe) {
            has_pipes = true;
            j += 1;
            while (l.tag(j) != .pipe) {
                if (l.tag(j) != .identifier) return l.fail(j, "guillotine-dsl: expected a parameter name");
                var param: Param = .{ .name = l.text(j), .kind = .word, .ty = "" };
                j += 1;
                if (l.tag(j) == .colon) {
                    const ty_begin = j + 1;
                    var k = ty_begin;
                    while (l.tag(k) != .comma and l.tag(k) != .pipe and l.tag(k) != .eof) k += 1;
                    if (k == ty_begin) return l.fail(k, "guillotine-dsl: expected a parameter type");
                    param.ty = try l.flat(ty_begin, k);
                    param.kind = if (k == ty_begin + 1 and l.isIdent(ty_begin, "Limbs")) .limbs else .imm;
                    j = k;
                }
                try params.append(l.arena, param);
                if (l.tag(j) == .comma) {
                    j += 1;
                } else if (l.tag(j) != .pipe) {
                    return l.fail(j, "guillotine-dsl: expected ',' or '|' in the parameter list");
                }
            }
            j += 1;
        }
        var words: usize = 0;
        var imms: usize = 0;
        var limbs: usize = 0;
        for (params.items) |p| switch (p.kind) {
            .word => words += 1,
            .imm => imms += 1,
            .limbs => limbs += 1,
        };
        if (!is_fusion and imms + limbs > 0) return l.fail(rp + 1, "guillotine-dsl: opcode parameters are untyped stack words");
        if (imms > 1 or limbs > 1) return l.fail(rp + 1, "guillotine-dsl: a fusion takes at most one immediate and one Limbs parameter");
        if (limbs == 1 and words > 0) return l.fail(rp + 1, "guillotine-dsl: a Limbs fusion cannot also bind stack words");

        // Form.
        const Form = enum { expr, value, void_, raw };
        var form: Form = undefined;
        var expr_begin: usize = 0;
        var semi: usize = 0;
        var lb: usize = 0;
        var close: usize = 0;
        var ret: []const u8 = "";
        switch (l.tag(j)) {
            .l_brace => {
                if (!raw or has_pipes) return l.fail(j, "guillotine-dsl: a handler body without '|...| ->' requires the .raw flag and no parameters");
                form = .raw;
                lb = j;
            },
            .equal_angle_bracket_right => {
                if (raw or !has_pipes) return l.fail(j, "guillotine-dsl: an expression handler needs '|...|' and cannot be .raw");
                form = .expr;
                expr_begin = j + 1;
                semi = l.exprEnd(expr_begin, false) orelse return l.fail(j, "guillotine-dsl: expected ';' after the handler expression");
                if (semi == expr_begin) return l.fail(semi, "guillotine-dsl: expected an expression after '=>'");
            },
            .arrow => {
                if (raw or !has_pipes) return l.fail(j, "guillotine-dsl: a block handler needs '|...|' and cannot be .raw");
                lb = j + 1;
                while (l.tag(lb) != .l_brace and l.tag(lb) != .eof and l.tag(lb) != .semicolon) lb += 1;
                if (l.tag(lb) != .l_brace or lb == j + 1) return l.fail(j, "guillotine-dsl: expected a return type and '{' after '->'");
                form = if (lb == j + 2 and l.isIdent(j + 1, "void")) .void_ else .value;
                ret = try l.flat(j + 1, lb);
                if (limbs == 1) return l.fail(j, "guillotine-dsl: a Limbs fusion must use the '=>' expression form");
            },
            else => return l.fail(j, "guillotine-dsl: expected '|params|', '=>', '->' or a .raw body"),
        }
        if (form != .expr) {
            close = l.matchClose(lb) orelse return l.fail(lb, "guillotine-dsl: unterminated handler body");
        }

        // Header and prologue, all on the declaration's first line.
        var h: std.ArrayList(u8) = .empty;
        const a = l.arena;
        const gas = if (form == .expr) "gas" else "_gas";
        try h.print(a, "fn {s}{s}", .{ l.text(name), signature });
        if (limbs == 1) {
            if (traced) try h.print(a, "N.before(self, .{s}, cursor, {s}, gas); ", .{ op, stack_init });
        } else {
            try h.print(a, "var s = {s}; ", .{stack_init});
            // The tuple discard keeps Zig from rejecting a body that never
            // touches `self`, `cursor`, `s` or `_gas`, and stays legal when it does.
            if (form != .expr) try h.appendSlice(a, "var _gas = gas; _ = .{ self, cursor, &s, &_gas }; ");
            if (form != .raw and traced) try h.print(a, "N.before(self, .{s}, cursor, s, {s}); ", .{ op, gas });
            if (form != .raw and traced and !is_fusion) {
                try h.print(
                    a,
                    "comptime {{ if (@hasDecl(FrameType, \"verifyOpcodeStackEffect\")) FrameType.verifyOpcodeStackEffect(.{s}, {d}, {d}); }} ",
                    .{ op, words, @intFromBool(form != .void_) },
                );
            }
        }
        var word_index: usize = 0;
        for (params.items) |p| switch (p.kind) {
            .imm => try h.print(a, "const {s}: {s} = cursor[1].push_inline.value; ", .{ p.name, p.ty }),
            .limbs => try h.print(a, "const {s}: [4]u64 = .{{ t0, t1, t2, t3 }}; ", .{p.name}),
            .word => {
                defer word_index += 1;
                const discard = eql(p.name, "_");
                if (form == .void_) {
                    // Consuming handlers pop their inputs at entry, top first.
                    if (discard) {
                        try h.appendSlice(a, "_ = s.pop_unsafe(); ");
                    } else {
                        try h.print(a, "const {s} = s.pop_unsafe(); ", .{p.name});
                    }
                } else if (!discard) {
                    // Peek, so `tailcall` and out-of-gas exits see the stack unmodified.
                    if (word_index == 0) {
                        try h.print(a, "const {s} = s.tos; ", .{p.name});
                    } else {
                        try h.print(a, "const {s} = s.sp[{d}]; ", .{ p.name, word_index });
                    }
                }
            },
        };

        try l.copyTo(l.toks[i].start);
        try l.emit(h.items);

        if (form == .expr) {
            if (limbs == 1) {
                try l.emit("const _fl: [4]u64 = ");
            } else if (words == 0) {
                try l.emit("s.push_unsafe(");
            } else if (words == 1) {
                try l.emit("s.tos = ");
            } else {
                try l.print("s.sp += {d}; s.tos = ", .{words - 1});
            }
            try l.skipTo(l.toks[expr_begin].start);
            l.i = expr_begin;
            try l.run(semi, .plain);
            try l.copyTo(l.toks[semi].start);
            if (limbs == 0 and words == 0) try l.emit(")");
            try l.copyTo(l.toks[semi].end);
            if (limbs == 1) try l.emit(" const s = N.StackView.init(sp, _fl[0], _fl[1], _fl[2], _fl[3]);");
            try l.print(" return N.next(self, .{s}, cursor, s, gas); }}", .{op});
            l.i = semi + 1;
            return true;
        }

        if (form == .value) try l.print("const _op_res: {s} = _op_blk: {{", .{ret});
        const append_next = form == .void_ and !l.endsWithExit(lb, close);
        try l.skipTo(l.toks[lb].end);
        l.i = lb + 1;
        try l.run(close, .{ .handler = .{
            .op = op,
            .mode = switch (form) {
                .value => .value,
                .void_ => .void_,
                else => .raw,
            },
        } });
        try l.copyTo(l.toks[close].start);
        switch (form) {
            .value => {
                try l.emit("}; ");
                if (words == 0) {
                    try l.emit("s.push_unsafe(_op_res); ");
                } else if (words == 1) {
                    try l.emit("s.tos = _op_res; ");
                } else {
                    try l.print("s.sp += {d}; s.tos = _op_res; ", .{words - 1});
                }
                try l.print("return N.next(self, .{s}, cursor, s, _gas); ", .{op});
            },
            .void_ => if (append_next) try l.print(" return N.next(self, .{s}, cursor, s, _gas); ", .{op}),
            else => {},
        }
        l.i = close;
        return true;
    }

    /// True when the last top-level statement of the body `{lb ... close}`
    /// always exits (`return`, `halt`, `jump`, `tailcall`, `unreachable`,
    /// `@panic`). Zig rejects code after such a statement, so the trailing
    /// `return N.next(...)` must be omitted.
    fn endsWithExit(l: *const Lowerer, lb: usize, close: usize) bool {
        if (close <= lb + 1 or l.tag(close - 1) != .semicolon) return false;
        var stmt = lb + 1;
        var after_block: ?usize = null;
        var j = lb + 1;
        while (j < close - 1) : (j += 1) {
            switch (l.toks[j].tag) {
                .l_paren, .l_bracket => j = l.matchClose(j) orelse return false,
                .l_brace => {
                    j = l.matchClose(j) orelse return false;
                    after_block = j + 1;
                },
                .semicolon => {
                    stmt = j + 1;
                    after_block = null;
                },
                else => {},
            }
        }
        if (l.isExitStart(stmt)) return true;
        if (after_block) |k| return l.isExitStart(k);
        return false;
    }

    /// True for the statement starts that AstGen itself treats as noreturn.
    fn isExitStart(l: *const Lowerer, k: usize) bool {
        return switch (l.tag(k)) {
            .keyword_return, .keyword_unreachable => true,
            .builtin => eql(l.text(k), "@panic") or eql(l.text(k), "@compileError") or eql(l.text(k), "@trap"),
            else => switch (l.primitiveAt(k)) {
                .halt, .jump, .tailcall => true,
                .none, .charge_gas => false,
            },
        };
    }

    // ---- brand ---------------------------------------------------------

    fn brandDecl(l: *Lowerer, i: usize) Error!bool {
        const eq = i + 2;
        const base_begin = i + 3;
        const semi = l.exprEnd(base_begin, false) orelse return l.fail(i, "guillotine-dsl: expected ';' after the brand declaration");
        var where: ?usize = null;
        var k = base_begin + 1;
        while (k < semi) : (k += 1) {
            switch (l.toks[k].tag) {
                .l_paren, .l_brace, .l_bracket => k = l.matchClose(k) orelse return l.fail(k, "guillotine-dsl: unbalanced bracket in the brand declaration"),
                .identifier => if (l.isIdent(k, "where")) {
                    where = k;
                    break;
                },
                else => {},
            }
        }
        const base_end = where orelse semi;
        if (base_end == base_begin) return l.fail(eq, "guillotine-dsl: expected a base type after '='");
        const base = try l.flat(base_begin, base_end);

        if (where) |w| {
            if (l.tag(w + 1) != .l_paren or l.tag(w + 2) != .identifier or l.tag(w + 3) != .r_paren or
                l.tag(w + 4) != .equal_angle_bracket_right or w + 5 >= semi)
            {
                return l.fail(w, "guillotine-dsl: expected 'where (x) => predicate'");
            }
        }

        try l.copyTo(l.toks[i].start);
        try l.emit("const");
        l.pos = l.toks[i].end;
        try l.copyTo(l.toks[eq].end);
        try l.emit(" struct { raw:");
        try l.copyTo(l.toks[base_end - 1].end);
        if (where) |w| {
            const p = l.text(w + 2);
            try l.print(", pub inline fn is({s}: {s}) bool {{ return (", .{ p, base });
            try l.skipTo(l.toks[w + 5].start);
            try l.copyTo(l.toks[semi - 1].end);
            try l.print("); }} pub inline fn make({s}: {s}) ?@This() {{ return if (is({s})) .{{ .raw = {s} }} else null; }} " ++
                "pub inline fn makeUnchecked({s}: {s}) @This() {{ return .{{ .raw = {s} }}; }} " ++
                "pub inline fn unwrap(self: @This()) {s} {{ return self.raw; }} }}", .{ p, base, p, p, p, base, p, base });
        } else {
            try l.print(", pub inline fn wrap(v: {s}) @This() {{ return .{{ .raw = v }}; }} " ++
                "pub inline fn unwrap(self: @This()) {s} {{ return self.raw; }} }}", .{ base, base });
        }
        l.i = semi;
        return true;
    }

    // ---- theorem -------------------------------------------------------

    fn theoremDecl(l: *Lowerer, i: usize) Error!bool {
        const lp = i + 2;
        const rp = l.matchClose(lp) orelse return l.fail(lp, "guillotine-dsl: unterminated '(' in theorem");
        const lb = rp + 1;
        if (l.tag(lb) != .l_brace) return l.fail(lb, "guillotine-dsl: expected '{' after the theorem parameters");
        const close = l.matchClose(lb) orelse return l.fail(lb, "guillotine-dsl: unterminated theorem body");

        var name = l.text(i + 1);
        if (name.len >= 3 and name[0] == '@') name = name[2 .. name.len - 1];

        try l.copyTo(l.toks[i].start);
        try l.print("test \"guillotine theorem: {s}\" {{ const _Thm = struct {{ fn check", .{name});
        try l.skipTo(l.toks[lp].start);
        try l.copyTo(l.toks[rp].end);
        try l.emit(" void");
        l.i = lb + 1;
        try l.run(close, .theorem);
        try l.copyTo(l.toks[close].end);
        // Referencing the function makes Sema analyze its body; nothing runs.
        try l.emit(" }; _ = &_Thm.check; }");
        l.i = close + 1;
        return true;
    }

    // ---- fn contracts --------------------------------------------------

    fn isClauseStart(l: *const Lowerer, j: usize) bool {
        if (l.tag(j) != .identifier) return false;
        // A clause follows a complete return type; a type never ends before
        // an identifier in Zig, so this position is free.
        switch (l.prevTag(j)) {
            .identifier, .r_paren, .r_brace => {},
            else => return false,
        }
        const t = l.text(j);
        if (eql(t, "requires") or eql(t, "ensures")) return l.tag(j + 1) == .l_paren;
        if (eql(t, "refines")) return l.tag(j + 1) == .identifier or l.tag(j + 1) == .builtin;
        return false;
    }

    /// Handles the `fn` at token `f`: strips contract clauses into a
    /// typecheck anchor, and lowers a nested function body as plain Zig.
    fn function(l: *Lowerer, f: usize, ctx: Ctx) Error!void {
        l.i = f + 1;
        var j = f + 1;
        if (l.tag(j) == .identifier) j += 1;
        if (l.tag(j) != .l_paren) return;
        const params_lp = j;
        const params_rp = l.matchClose(params_lp) orelse return;
        j = params_rp + 1;
        while (true) {
            switch (l.tag(j)) {
                .keyword_align, .keyword_addrspace, .keyword_linksection, .keyword_callconv => {},
                else => break,
            }
            if (l.tag(j + 1) != .l_paren) return;
            j = (l.matchClose(j + 1) orelse return) + 1;
        }
        const ret_begin = j;

        var clause: ?usize = null;
        var body: ?usize = null;
        var in_container = false;
        scan: while (j < l.toks.len) : (j += 1) {
            switch (l.toks[j].tag) {
                .keyword_struct, .keyword_enum, .keyword_union, .keyword_opaque, .keyword_error => in_container = true,
                .l_paren, .l_bracket => j = l.matchClose(j) orelse return,
                .l_brace => {
                    if (!in_container) {
                        body = j;
                        break :scan;
                    }
                    in_container = false;
                    j = l.matchClose(j) orelse return;
                },
                .r_paren, .r_bracket, .r_brace, .semicolon, .comma, .equal => break :scan,
                .identifier => if (clause == null and j > ret_begin and l.isClauseStart(j)) {
                    clause = j;
                },
                else => {},
            }
        }

        const lb = body orelse {
            if (clause) |c| _ = try l.fail(c, "guillotine-dsl: contract clauses require a function body");
            return;
        };
        if (clause) |c| {
            if (try l.contractAnchor(params_lp, params_rp, ret_begin, c, lb)) |anchor| {
                try l.copyTo(l.toks[c - 1].end);
                try l.emit(" ");
                try l.skipTo(l.toks[lb].start);
                try l.copyTo(l.toks[lb].end);
                try l.emit(" ");
                try l.emit(anchor);
            }
        }
        if (ctx != .plain) {
            // A nested function is plain Zig, not part of the handler or theorem.
            const close = l.matchClose(lb) orelse return;
            l.i = lb + 1;
            try l.run(close, .plain);
            l.i = close;
        } else {
            l.i = lb + 1;
        }
    }

    /// Builds the anchor statement for the clauses in `[clause, lb)`, or
    /// reports a diagnostic and returns null.
    fn contractAnchor(
        l: *Lowerer,
        params_lp: usize,
        params_rp: usize,
        ret_begin: usize,
        clause: usize,
        lb: usize,
    ) Error!?[]const u8 {
        const a = l.arena;

        // `!T` has no spelled error set: bind the payload type instead.
        const inferred_error = l.tag(ret_begin) == .bang;
        const ret = try l.flat(if (inferred_error) ret_begin + 1 else ret_begin, clause);

        var names: std.ArrayList(u8) = .empty;
        var k = params_lp + 1;
        while (k < params_rp) {
            var q = k;
            while (true) : (q += 1) switch (l.tag(q)) {
                .keyword_comptime, .keyword_noalias, .doc_comment => {},
                else => break,
            };
            if (l.tag(q) == .identifier and l.tag(q + 1) == .colon) {
                if (names.items.len > 0) try names.appendSlice(a, ", ");
                try names.appendSlice(a, l.text(q));
            }
            while (k < params_rp and l.tag(k) != .comma) : (k += 1) switch (l.tag(k)) {
                .l_paren, .l_brace, .l_bracket => k = l.matchClose(k) orelse return null,
                else => {},
            };
            k += 1;
        }

        var out: std.ArrayList(u8) = .empty;
        // A runtime-false branch: Sema typechecks it, the optimizer deletes it.
        try out.appendSlice(a, "var _gz_never = false; _ = &_gz_never; if (_gz_never) { ");
        k = clause;
        while (k < lb) {
            if ((l.isIdent(k, "requires") or l.isIdent(k, "ensures")) and l.tag(k + 1) == .l_paren) {
                const rp = l.matchClose(k + 1) orelse return null;
                if (rp >= lb) return null;
                if (l.isIdent(k, "requires")) {
                    if (rp == k + 2) {
                        _ = try l.fail(k, "guillotine-dsl: requires() needs a boolean expression");
                        return null;
                    }
                    try out.print(a, "_ = @as(bool, {s}); ", .{try l.flat(k + 2, rp)});
                } else {
                    if (l.tag(k + 2) != .pipe or l.tag(k + 3) != .identifier or l.tag(k + 4) != .pipe or rp <= k + 5) {
                        _ = try l.fail(k, "guillotine-dsl: expected 'ensures(|result| predicate)'");
                        return null;
                    }
                    const r = l.text(k + 3);
                    try out.print(a, "{{ var {s}: {s} = undefined; _ = &{s}; _ = @as(bool, {s}); }} ", .{
                        r, ret, r, try l.flat(k + 5, rp),
                    });
                }
                k = rp + 1;
            } else if (l.isIdent(k, "refines")) {
                var e = k + 1;
                while (e < lb) : (e += 1) {
                    switch (l.tag(e)) {
                        .l_paren, .l_bracket, .l_brace => e = l.matchClose(e) orelse return null,
                        .identifier => if (e > k + 1 and l.isClauseStart(e)) break,
                        else => {},
                    }
                }
                if (e == k + 1 or e > lb) {
                    _ = try l.fail(k, "guillotine-dsl: expected a reference function after 'refines'");
                    return null;
                }
                const target = try l.flat(k + 1, e);
                if (inferred_error) {
                    try out.print(a, "_ = @as({s}, {s}({s}) catch undefined); ", .{ ret, target, names.items });
                } else {
                    try out.print(a, "_ = @as({s}, {s}({s})); ", .{ ret, target, names.items });
                }
                k = e;
            } else {
                _ = try l.fail(k, "guillotine-dsl: expected 'requires(...)', 'ensures(|r| ...)', 'refines target' or '{'");
                return null;
            }
        }
        try out.append(a, '}');
        return out.items;
    }
};
