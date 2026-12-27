//! Token-accurate TigerStyle linter for Guillotine strict files.
//!
//! The linter walks `std.zig.Tokenizer` output, so comments, string literals,
//! multiline strings, char literals and `@"..."` identifiers never match a
//! rule. `test` blocks are skipped. A trailing line comment containing
//! `// @allow-tigerstyle` exempts that line.

const std = @import("std");
const Token = std.zig.Token;

pub const strict_marker = "// @guillotine-strict";
pub const allow_marker = "// @allow-tigerstyle";

pub const Violation = struct {
    /// 1-based line of the offending token.
    line: usize,
    /// 1-based column of the offending token.
    col: usize,
    rule: []const u8,
    message: []const u8,
};

/// A violation plus the byte range a rewriter must replace to reject it.
/// `start == end` means "insert at this offset".
pub const Finding = struct {
    start: usize,
    end: usize,
    /// The replacement sits in statement position and needs a trailing `;`.
    statement: bool,
    violation: Violation,
};

const msg_panic = "@panic is forbidden; return an error instead";
const msg_unreachable = "unreachable is forbidden; handle the case or return an error";
const msg_assert = "std.debug.assert is forbidden; validate and return an error";
const msg_print = "std.debug.print is forbidden; use the tracer or a logger";
const msg_empty_catch = "empty catch swallows the error; handle or propagate it";
const msg_swallowed_catch = "catch with a placeholder value swallows the error; handle or propagate it";
const msg_not_implemented = "error.NotImplemented stubs are forbidden; implement the path";

/// Returns true when one of the first 20 lines is a `// @guillotine-strict`
/// comment line. The marker must start the line (after indentation), so a
/// marker quoted inside a string literal never enables strict mode.
pub fn isStrictEnabled(source: [:0]const u8) bool {
    var line_start: usize = 0;
    var line_no: usize = 0;
    while (line_no < 20 and line_start <= source.len) : (line_no += 1) {
        var line_end = line_start;
        while (line_end < source.len and source[line_end] != '\n') line_end += 1;
        const line = std.mem.trimStart(u8, source[line_start..line_end], " \t\r");
        if (std.mem.startsWith(u8, line, strict_marker)) return true;
        line_start = line_end + 1;
    }
    return false;
}

/// Reports every TigerStyle violation in `source`. The caller frees the slice;
/// `rule` and `message` are static strings.
pub fn check(gpa: std.mem.Allocator, source: [:0]const u8) ![]Violation {
    const findings = try scan(gpa, source);
    defer gpa.free(findings);
    const out = try gpa.alloc(Violation, findings.len);
    for (findings, out) |f, *v| v.* = f.violation;
    return out;
}

const Tok = struct { tag: Token.Tag, start: usize, end: usize };

/// Like `check`, and also reports the byte range of each offending construct,
/// in source order. The caller frees the slice.
pub fn scan(gpa: std.mem.Allocator, source: [:0]const u8) ![]Finding {
    var toks: std.ArrayList(Tok) = .empty;
    defer toks.deinit(gpa);
    var tokenizer = std.zig.Tokenizer.init(source);
    while (true) {
        const t = tokenizer.next();
        if (t.tag == .eof) break;
        try toks.append(gpa, .{ .tag = t.tag, .start = t.loc.start, .end = t.loc.end });
    }

    var s: Scanner = .{ .gpa = gpa, .source = source, .toks = toks.items };
    errdefer s.out.deinit(gpa);

    var i: usize = 0;
    while (i < s.toks.len) : (i += 1) {
        switch (s.toks[i].tag) {
            .keyword_test => {
                // `test {`, `test "name" {`, `test ident {`, `test @"name" {`.
                var j = i + 1;
                if (j < s.toks.len and (s.toks[j].tag == .string_literal or s.toks[j].tag == .identifier)) j += 1;
                if (j < s.toks.len and s.toks[j].tag == .l_brace) {
                    var depth: usize = 0;
                    while (j < s.toks.len) : (j += 1) {
                        if (s.toks[j].tag == .l_brace) depth += 1;
                        if (s.toks[j].tag == .r_brace) {
                            depth -= 1;
                            if (depth == 0) break;
                        }
                    }
                    i = j;
                }
            },
            .builtin => {
                if (s.is(i, "@panic") and s.tagAt(i + 1) == .l_paren) {
                    try s.report(i, i, false, false, "panic", msg_panic);
                }
            },
            .keyword_unreachable => try s.report(i, i, false, false, "unreachable", msg_unreachable),
            .identifier => {
                if (s.is(i, "std") and s.tagAt(i + 1) == .period and s.isIdent(i + 2, "debug") and
                    s.tagAt(i + 3) == .period and s.tagAt(i + 4) == .identifier)
                {
                    if (s.is(i + 4, "assert")) {
                        try s.report(i, i, false, false, "std.debug.assert", msg_assert);
                    } else if (s.is(i + 4, "print")) {
                        try s.report(i, i, false, false, "std.debug.print", msg_print);
                    }
                }
            },
            .keyword_catch => {
                var j = i + 1;
                // Optional `|payload|`.
                if (s.tagAt(j) == .pipe and s.tagAt(j + 1) == .identifier and s.tagAt(j + 2) == .pipe) j += 3;
                if (s.tagAt(j) == .l_brace and s.tagAt(j + 1) == .r_brace) {
                    // Insert inside the braces.
                    try s.report(j, j, true, true, "empty_catch", msg_empty_catch);
                } else if (s.isIdent(j, "null") or s.isIdent(j, "undefined")) {
                    try s.report(j, j, false, false, "swallowed_catch", msg_swallowed_catch);
                } else if (s.tagAt(j) == .ampersand and s.tagAt(j + 1) == .period and
                    s.tagAt(j + 2) == .l_brace and s.tagAt(j + 3) == .r_brace)
                {
                    try s.report(j, j + 3, false, false, "swallowed_catch", msg_swallowed_catch);
                }
            },
            .keyword_error => {
                if (s.tagAt(i + 1) == .period and s.isIdent(i + 2, "NotImplemented")) {
                    try s.report(i, i, false, false, "not_implemented", msg_not_implemented);
                }
            },
            else => {},
        }
    }
    return s.out.toOwnedSlice(gpa);
}

const Scanner = struct {
    gpa: std.mem.Allocator,
    source: [:0]const u8,
    toks: []const Tok,
    out: std.ArrayList(Finding) = .empty,
    // Incremental line tracking: findings arrive in source order.
    line: usize = 1,
    line_start: usize = 0,
    cursor: usize = 0,

    fn tagAt(s: *const Scanner, i: usize) Token.Tag {
        return if (i < s.toks.len) s.toks[i].tag else .eof;
    }

    fn is(s: *const Scanner, i: usize, text: []const u8) bool {
        return i < s.toks.len and std.mem.eql(u8, s.source[s.toks[i].start..s.toks[i].end], text);
    }

    fn isIdent(s: *const Scanner, i: usize, text: []const u8) bool {
        return s.tagAt(i) == .identifier and s.is(i, text);
    }

    /// Reports the construct spanning tokens `first..=last`. With
    /// `after_first`, the rewrite range is the empty range right after token
    /// `first` (used to fill an empty `{}`).
    fn report(
        s: *Scanner,
        first: usize,
        last: usize,
        after_first: bool,
        statement: bool,
        rule: []const u8,
        message: []const u8,
    ) !void {
        const start = s.toks[first].start;
        while (s.cursor < start) : (s.cursor += 1) {
            if (s.source[s.cursor] == '\n') {
                s.line += 1;
                s.line_start = s.cursor + 1;
            }
        }
        var line_end = start;
        while (line_end < s.source.len and s.source[line_end] != '\n') line_end += 1;
        // The tokenizer skips ordinary line comments. Only the gap after
        // the last token can contain one. A multiline string token may
        // include the newline itself, leaving no gap on this line.
        var tail = s.toks[first].end;
        for (s.toks[first + 1 ..]) |tok| {
            if (tok.start >= line_end) break;
            tail = tok.end;
        }
        if (tail < line_end and std.mem.find(u8, s.source[tail..line_end], allow_marker) != null) return;

        try s.out.append(s.gpa, .{
            .start = if (after_first) s.toks[first].end else start,
            .end = if (after_first) s.toks[first].end else s.toks[last].end,
            .statement = statement,
            .violation = .{
                .line = s.line,
                .col = start - s.line_start + 1,
                .rule = rule,
                .message = message,
            },
        });
    }
};

test "quoted allow markers do not suppress findings on either side" {
    const source =
        \\@panic("// @allow-tigerstyle");
        \\const @"// @allow-tigerstyle" = unreachable;
        \\std.debug.print("escaped \" // @allow-tigerstyle", .{});
        \\const message = if (flag) unreachable else \\// @allow-tigerstyle
        \\;
    ;
    const findings = try scan(std.testing.allocator, source);
    defer std.testing.allocator.free(findings);
    try std.testing.expectEqual(4, findings.len);
    for (findings, [_][]const u8{ "panic", "unreachable", "std.debug.print", "unreachable" }, 1..) |finding, rule, line| {
        try std.testing.expectEqualStrings(rule, finding.violation.rule);
        try std.testing.expectEqual(line, finding.violation.line);
    }
}

test "real trailing allow comments apply only to the current line" {
    const source = "@panic(\"// @allow-tigerstyle\"); // @allow-tigerstyle: reason\r\n" ++
        "unreachable;\r\n" ++
        "std.debug.assert(ok); unreachable; // @allow-tigerstyle";
    const findings = try scan(std.testing.allocator, source);
    defer std.testing.allocator.free(findings);
    try std.testing.expectEqual(1, findings.len);
    try std.testing.expectEqual(2, findings[0].violation.line);
    try std.testing.expectEqual(1, findings[0].violation.col);
    try std.testing.expectEqualStrings("unreachable", source[findings[0].start..findings[0].end]);
}
