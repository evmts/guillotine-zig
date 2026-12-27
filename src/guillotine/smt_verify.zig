//! Symbolic execution of the contract-bearing, pure integer subset of Zig.
//! Every satisfiability query is quantifier-free. Free input constants stand
//! for a proposed counterexample. Unsupported syntax is a verification error.
const std = @import("std");
const Str = []const u8;
const Allocator = std.mem.Allocator;
const Bytes = std.ArrayList(u8);
const eq = std.mem.eql;

pub const VerifyOptions = struct {
    solver: ?[]const u8 = null,
    emit_smt_dir: ?[]const u8 = null,
    emit_ir_harness: ?[]const u8 = null,
    verbose: bool = false,
};
pub const ObligationStatus = enum { proved, failed, vacuous, unsupported, solver_error };
pub const ObligationResult = struct {
    name: Str,
    kind: Str,
    file: Str,
    line: usize,
    status: ObligationStatus,
    detail: Str,
};
pub const VerifySummary = struct {
    proved: usize = 0,
    failed: usize = 0,
    vacuous: usize = 0,
    unsupported: usize = 0,
    results: []ObligationResult = &.{},

    pub fn deinit(self: *VerifySummary, gpa: Allocator) void {
        for (self.results) |r| {
            gpa.free(r.name);
            gpa.free(r.file);
            gpa.free(r.detail);
        }
        gpa.free(self.results);
        self.* = .{};
    }
};
// An escaped Zig identifier may contain path separators or SMT metacharacters.
fn safeName(a: Allocator, name: Str) !Str {
    var buf: Bytes = .empty;
    for (name) |ch| {
        if (std.ascii.isAlphanumeric(ch) or ch == '_' or ch == '.' or ch == '-') try buf.append(a, ch) else try buf.print(a, "${x:0>2}", .{ch});
    }
    return buf.items;
}
fn same(a: Str, b: Str) bool {
    return eq(u8, a, b);
}
const Range = struct { start: usize, end: usize };
const Tok = struct { s: Str, offset: usize = 0, mate: usize = 0, line: usize };
const Param = struct { name: Str, ty: Range, ct: bool };
const Post = struct { name: Str, expr: Range };
const Decl = struct {
    name: Str,
    scope: Str,
    line: usize,
    body: Range,
    keyword: usize,
    params: []Param,
    ret: Range,
    theorem: bool,
    pre: []Range,
    post: []Post,
    ref: ?Str,
};
const Global = struct { name: Str, scope: Str, ty: ?Range, value: Range, brand: bool = false, pred: ?Post = null };

const Instance = struct { decl: usize, args: []V, suffix: Str };
fn generic(d: Decl) bool {
    for (d.params) |p| if (p.ct) return true;
    return false;
}
fn contracted(d: Decl) bool {
    return d.theorem or d.pre.len != 0 or d.post.len != 0 or d.ref != null;
}

const RemainderCertificate = struct { fast: usize, reference: usize, site: Range, bits: u16 };
const Module = struct {
    certificates: std.ArrayList(RemainderCertificate) = .empty,
    instances: std.ArrayList(Instance) = .empty,
    a: Allocator,
    source: Str,
    toks: []Tok,
    funcs: std.ArrayList(Decl) = .empty,
    globals: std.ArrayList(Global) = .empty,
    fn parse(a: Allocator, src: [:0]const u8) !Module {
        var lex = std.zig.Tokenizer.init(src);
        var tokens: std.ArrayList(Tok) = .empty;
        var stack: std.ArrayList(usize) = .empty;
        var line: usize = 1;
        var offset: usize = 0;
        while (true) {
            const t = lex.next();
            if (t.tag == .eof) break;
            if (t.tag == .doc_comment or t.tag == .container_doc_comment) continue;
            line += std.mem.count(u8, src[offset..t.loc.start], "\n");
            offset = t.loc.start;
            const s = src[t.loc.start..t.loc.end];
            const n = tokens.items.len;
            try tokens.append(a, .{ .s = s, .offset = t.loc.start, .line = line });
            if (same(s, "(") or same(s, "[") or same(s, "{")) try stack.append(a, n);
            if (same(s, ")") or same(s, "]") or same(s, "}")) {
                const k = stack.pop() orelse return error.UnbalancedDelimiter;
                if (tokens.items[k].s[0] != switch (s[0]) {
                    ')' => @as(u8, '('),
                    ']' => '[',
                    else => '{',
                }) return error.UnbalancedDelimiter;
                tokens.items[k].mate = n;
            }
        }
        if (stack.items.len != 0) return error.UnbalancedDelimiter;
        var m: Module = .{ .a = a, .source = src, .toks = tokens.items };
        try m.scan("", 0, m.toks.len);
        return m;
    }
    fn slice(m: *const Module, r: Range) Str {
        if (r.start >= r.end) return "";
        const last = m.toks[r.end - 1];
        return m.source[m.toks[r.start].offset .. last.offset + last.s.len];
    }
    fn at(m: *const Module, i: usize) Str {
        return if (i < m.toks.len) m.toks[i].s else "";
    }
    fn next(m: *const Module, i: usize) usize {
        return if (i < m.toks.len and m.toks[i].mate > i) m.toks[i].mate + 1 else i + 1;
    }
    fn find(m: *const Module, start: usize, end: usize, key: Str) usize {
        var i = start;
        while (i < end and !same(m.at(i), key)) i = m.next(i);
        return @min(i, end);
    }
    fn join(m: *Module, scope: Str, name: Str) !Str {
        return if (scope.len == 0) name else std.fmt.allocPrint(m.a, "{s}.{s}", .{ scope, name });
    }
    fn scan(m: *Module, scope: Str, start: usize, end: usize) anyerror!void {
        var i = start;
        while (i < end) {
            const word = m.at(i);
            const previous = if (i == start) "" else m.at(i - 1);
            const declaration_start = i == start or same(previous, "pub") or same(previous, ",") or same(previous, ";") or same(previous, "}");
            if (declaration_start and ((same(word, "const") and (same(m.at(i + 2), "=") or same(m.at(i + 2), ":"))) or
                (same(word, "brand") and same(m.at(i + 2), "="))))
            {
                const brand = same(word, "brand");
                const name = m.at(i + 1);
                const stop = m.find(i + 2, end, ";");
                const assign = m.find(i + 2, stop, "=");
                if (assign == stop) {
                    i += 1;
                    continue;
                }
                const val = assign + 1;
                const where = if (brand) m.find(val + 1, stop, "where") else stop;
                var g: Global = .{ .scope = scope, .name = name, .brand = brand, .ty = if (same(m.at(i + 2), ":")) .{ .start = i + 3, .end = assign } else null, .value = .{ .start = val, .end = where } };
                if (where < stop) {
                    if (!same(m.at(where + 1), "(") or !same(m.at(where + 3), ")") or !same(m.at(where + 4), "=>")) return error.MalformedBrand;
                    g.pred = .{ .name = m.at(where + 2), .expr = .{ .start = where + 5, .end = stop } };
                }
                try m.globals.append(m.a, g);
                if (same(m.at(val), "struct") or same(m.at(val), "union") or same(m.at(val), "enum") or same(m.at(val), "opaque") or same(m.at(val), "extern") or same(m.at(val), "packed")) {
                    const b = m.find(val, stop, "{");
                    if (b < stop) try m.scan(try m.join(scope, name), b + 1, m.toks[b].mate);
                }
                i = stop + 1;
            } else if ((same(word, "fn") or same(word, "theorem")) and same(m.at(i + 2), "(")) {
                const th = same(word, "theorem");
                const close = m.toks[i + 2].mate;
                var params: std.ArrayList(Param) = .empty;
                var p = i + 3;
                while (p < close) {
                    const comma = m.find(p, close, ",");
                    const ct = same(m.at(p), "comptime");
                    if (ct or same(m.at(p), "noalias")) p += 1;
                    try params.append(m.a, .{ .name = m.at(p), .ty = .{ .start = @min(p + 2, comma), .end = comma }, .ct = ct });
                    p = comma + 1;
                }
                p = close + 1;
                while (p < end and !same(m.at(p), "{") and !same(m.at(p), ";")) : (p = m.next(p)) {
                    if ((!th and p == close + 1) or same(m.at(p - 1), ".")) continue;
                    if (same(m.at(p), "refines") or ((same(m.at(p), "requires") or same(m.at(p), "ensures")) and same(m.at(p + 1), "("))) break;
                }
                const ret: Range = .{ .start = close + 1, .end = p };
                var pre: std.ArrayList(Range) = .empty;
                var post: std.ArrayList(Post) = .empty;
                var ref: ?Str = null;
                while (p < end and !same(m.at(p), "{") and !same(m.at(p), ";")) {
                    if (same(m.at(p), "refines")) {
                        if (ref != null or p + 1 >= end) return error.MalformedContract;
                        ref = m.at(p + 1);
                        p += 2;
                        while (same(m.at(p), ".")) {
                            if (p + 1 >= end) return error.MalformedContract;
                            ref = try m.join(ref.?, m.at(p + 1));
                            p += 2;
                        }
                        continue;
                    }
                    if (!same(m.at(p + 1), "(")) return error.MalformedContract;
                    const e = m.toks[p + 1].mate;
                    if (same(m.at(p), "requires")) try pre.append(m.a, .{ .start = p + 2, .end = e }) else if (same(m.at(p), "ensures") and same(m.at(p + 2), "|") and same(m.at(p + 4), "|"))
                        try post.append(m.a, .{ .name = m.at(p + 3), .expr = .{ .start = p + 5, .end = e } })
                    else
                        return error.MalformedContract;
                    p = e + 1;
                }
                if (same(m.at(p), "{")) {
                    try m.funcs.append(m.a, .{ .keyword = i, .scope = scope, .name = m.at(i + 1), .line = m.toks[i].line, .body = .{ .start = p + 1, .end = m.toks[p].mate }, .params = params.items, .ret = ret, .theorem = th, .pre = pre.items, .post = post.items, .ref = ref });
                } else if (th or pre.items.len + post.items.len != 0 or ref != null) return error.MissingBody;
                i = m.next(p);
            } else i = m.next(i);
        }
    }
};

const Kind = enum { unknown, int, boolean, literal, optional, array, tuple, nil, meta };
const Ty = struct {
    k: Kind = .unknown,
    bits: u16 = 0,
    signed: bool = false,
    len: u16 = 1,
    inner: Kind = .int,
    const boolean: Ty = .{ .k = .boolean, .bits = 1 };
    fn int(n: u16) Ty {
        return .{ .k = .int, .bits = n };
    }
    fn width(t: Ty) u16 {
        return switch (t.k) {
            .array => t.bits * t.len,
            .optional => t.elem().width() + 1,
            .tuple => t.bits + 1,
            else => t.bits,
        };
    }
    fn elem(t: Ty) Ty {
        return .{ .k = if (t.k == .optional) t.inner else .int, .bits = t.bits, .signed = t.signed, .len = if (t.k == .optional) t.len else 1 };
    }
    fn optionalOf(t: Ty) !Ty {
        if (t.k != .int and t.k != .boolean and t.k != .array) return error.UnsupportedType;
        var opt = t;
        opt.inner = t.k;
        opt.k = .optional;
        return opt;
    }
};
const V = struct {
    t: Ty,
    s: Str = "",
    n: ?i1024 = null,
    meta: Ty = .{},
    fn lit(n: i1024) V {
        return .{ .t = .{ .k = .literal }, .n = n };
    }
    fn bv(t: Ty, s: Str) V {
        return .{ .t = t, .s = s };
    }
    fn boolean(s: Str) V {
        return bv(Ty.boolean, s);
    }
};
const Binding = struct { name: Str, v: V };
const Frame = struct {
    scope: Str,
    locals: std.ArrayList(Binding) = .empty,
    ret: Ty = .{},
    result: ?V = null,
    path: Str = "true",
    theorem: bool = false,
    fn lookup(f: *Frame, name: Str) ?*V {
        var i = f.locals.items.len;
        while (i > 0) {
            i -= 1;
            if (same(f.locals.items[i].name, name)) return &f.locals.items[i].v;
        }
        return null;
    }
};
const Cursor = struct {
    m: *Module,
    i: usize,
    end: usize,
    fn peek(c: Cursor) Str {
        return if (c.i < c.end) c.m.at(c.i) else "";
    }
    fn take(c: *Cursor) !Str {
        if (c.i >= c.end) return error.UnexpectedEnd;
        c.i += 1;
        return c.m.at(c.i - 1);
    }
    fn eat(c: *Cursor, s: Str) bool {
        if (!same(c.peek(), s)) return false;
        c.i += 1;
        return true;
    }
    fn need(c: *Cursor, s: Str) !void {
        if (!c.eat(s)) return error.UnexpectedToken;
    }
    fn group(c: *Cursor, s: Str) !Range {
        if (!same(c.peek(), s)) return error.ExpectedGroup;
        const k = c.i;
        c.i = c.m.next(k);
        if (c.i > c.end) return error.UnexpectedEnd;
        return .{ .start = k + 1, .end = c.i - 1 };
    }
};
const Engine = struct {
    a: Allocator,
    m: *Module,
    code: Bytes = .empty,
    serial: usize = 0,
    depth: usize = 0,
    reference_frame: ?*Frame = null,
    reduced_site: ?Range = null,
    reduced_width: u16 = 0,
    hypotheses: std.ArrayList(Str) = .empty,
    claims: std.ArrayList(Str) = .empty,
    safety: std.ArrayList(Str) = .empty,
    where: usize = 0,
    solver: *Solver,
    instance: ?Instance = null,
    fn fmt(e: *Engine, comptime pattern: Str, args: anytype) !Str {
        return std.fmt.allocPrint(e.a, pattern, args);
    }
    fn cur(e: *Engine, r: Range) Cursor {
        return .{ .m = e.m, .i = r.start, .end = r.end };
    }
    fn bind(e: *Engine, f: *Frame, name: Str, v: V) !void {
        try f.locals.append(e.a, .{ .name = name, .v = v });
    }
    fn sort(e: *Engine, t: Ty) !Str {
        return if (t.k == .boolean) "Bool" else e.fmt("(_ BitVec {d})", .{t.width()});
    }
    fn term(e: *Engine, t: Ty, rhs: Str) !V {
        if (e.serial >= 100000) return error.TermLimit;
        const s = try e.fmt("v{d}", .{e.serial});
        e.serial += 1;
        try e.code.print(e.a, "(declare-fun {s} () {s})\n(assert (= {s} {s}))\n", .{ s, try e.sort(t), s, rhs });
        return V.bv(t, s);
    }
    fn op(e: *Engine, t: Ty, name: Str, a: Str, b: Str) !V {
        return e.term(t, try e.fmt("({s} {s} {s})", .{ name, a, b }));
    }
    fn both(e: *Engine, a: Str, b: Str) !Str {
        if (same(a, "false") or same(b, "false")) return "false";
        if (same(a, "true") or same(a, b)) return b;
        if (same(b, "true")) return a;
        return (try e.op(Ty.boolean, "and", a, b)).s;
    }
    fn neg(e: *Engine, s: Str) !Str {
        if (same(s, "true")) return "false";
        if (same(s, "false")) return "true";
        return (try e.term(Ty.boolean, try e.fmt("(not {s})", .{s}))).s;
    }
    fn guarded(e: *Engine, path: Str, claim: Str) !Str {
        return if (same(path, "true")) claim else (try e.op(Ty.boolean, "=>", path, claim)).s;
    }
    fn safe(e: *Engine, f: *Frame, claim: Str) !void {
        try e.safety.append(e.a, try e.guarded(f.path, claim));
    }
    fn resolves(parent: Str, reference: Str, scope: Str, decl_name: Str) bool {
        const dot = std.mem.lastIndexOfScalar(u8, reference, '.') orelse return same(reference, decl_name) and same(scope, parent);
        if (!same(reference[dot + 1 ..], decl_name)) return false;
        if (parent.len == 0) return same(scope, reference[0..dot]);
        return scope.len == parent.len + 1 + dot and std.mem.startsWith(u8, scope, parent) and scope[parent.len] == '.' and same(scope[parent.len + 1 ..], reference[0..dot]);
    }
    fn lookupGlobal(e: *Engine, scope: Str, name: Str) ?Global {
        var parent = scope;
        while (true) {
            for (e.m.globals.items) |g| if (resolves(parent, name, g.scope, g.name)) return g;
            if (parent.len == 0) return null;
            parent = parent[0 .. std.mem.lastIndexOfScalar(u8, parent, '.') orelse 0];
        }
    }
    fn decl(e: *Engine, scope: Str, name: Str) !Decl {
        var parent = scope;
        while (true) {
            for (e.m.funcs.items) |d| {
                if (resolves(parent, name, d.scope, d.name)) return d;
            }
            if (parent.len == 0) return error.UnknownFunction;
            parent = parent[0 .. std.mem.lastIndexOfScalar(u8, parent, '.') orelse 0];
        }
    }
    fn builtinType(s: Str) ?Ty {
        if (same(s, "usize")) return Ty.int(64);
        if (same(s, "isize")) return .{ .k = .int, .signed = true, .bits = 64 };
        if (same(s, "bool")) return Ty.boolean;
        if (s.len < 2 or (s[0] != 'u' and s[0] != 'i')) return null;
        const n = std.fmt.parseInt(u16, s[1..], 10) catch return null;
        if (n == 0 or n > 512) return null;
        return .{ .k = .int, .bits = n, .signed = s[0] == 'i' };
    }
    fn typeOf(e: *Engine, f: *Frame, r: Range) anyerror!Ty {
        if (e.depth > 96) return error.RecursionLimit;
        e.depth += 1;
        defer e.depth -= 1;
        var c = e.cur(r);
        const optional = c.eat("?");
        var len: ?u16 = null;
        if (c.eat("[")) {
            len = try std.fmt.parseInt(u16, try c.take(), 10);
            try c.need("]");
            if (len.? == 0 or len.? > 32) return error.ArrayLength;
        }
        var name = try c.take();
        while (c.eat(".")) name = try e.fmt("{s}.{s}", .{ name, try c.take() });
        if (c.i != c.end) return error.UnsupportedType;
        var t = if (builtinType(name)) |b| b else if (f.lookup(name)) |v| blk: {
            if (v.t.k != .meta) return error.ExpectedType;
            break :blk v.meta;
        } else if (e.lookupGlobal(f.scope, name)) |g| blk: {
            var outer: Frame = .{ .scope = g.scope };
            break :blk try e.typeOf(&outer, g.value);
        } else return error.UnsupportedType;
        if (len) |n| {
            if (t.k != .int) return error.UnsupportedType;
            t.k = .array;
            t.len = n;
        }
        return if (optional) t.optionalOf() else t;
    }
    fn num(e: *Engine, t: Ty, n: i1024) !V {
        if (t.k != .int) return error.ExpectedInteger;
        const bound = @as(i1024, 1) << @intCast(t.bits - @intFromBool(t.signed));
        if (n >= bound or n < (if (t.signed) -bound else @as(i1024, 0))) return error.LiteralOutOfRange;
        const u: u1024 = @intCast(if (n < 0) n + (@as(i1024, 1) << @intCast(t.bits)) else n);
        return .{ .t = t, .n = n, .s = try e.fmt("(_ bv{d} {d})", .{ u, t.bits }) };
    }
    fn extract(e: *Engine, v: V, t: Ty, lo: u16) !V {
        const bits = try e.fmt("((_ extract {d} {d}) {s})", .{ lo + t.width() - 1, lo, v.s });
        return if (t.k == .boolean) e.op(Ty.boolean, "=", bits, "#b1") else e.term(t, bits);
    }
    fn resize(e: *Engine, v: V, t: Ty) !V {
        if (v.t.k == .literal) return e.num(t, v.n.?);
        if (t.k != .int or v.t.k != .int) return error.ExpectedInteger;
        if (v.t.bits == t.bits) return V.bv(t, v.s);
        if (v.t.bits > t.bits) return e.extract(v, t, 0);
        return e.term(t, try e.fmt("((_ {s}_extend {d}) {s})", .{ if (v.t.signed) "sign" else "zero", t.bits - v.t.bits, v.s }));
    }
    fn coerce(e: *Engine, v: V, t: Ty) anyerror!V {
        if (t.k == .unknown or std.meta.eql(t, v.t)) return v;
        if (t.k == .optional) {
            if (v.t.k == .nil) return V.bv(t, try e.fmt("(_ bv0 {d})", .{t.width()}));
            if (v.t.k == .optional) {
                const payload = try e.extract(v, v.t.elem(), 0);
                const some = try e.coerce(try e.coerce(payload, t.elem()), t);
                return e.choose(try e.present(v), some, try e.coerce(.{ .t = .{ .k = .nil } }, t), t);
            }
            const x = try e.coerce(v, t.elem());
            const bits = if (x.t.k == .boolean) try e.fmt("(ite {s} #b1 #b0)", .{x.s}) else x.s;
            return e.op(t, "concat", "#b1", bits);
        }
        if (t.k == .int and v.t.k == .int and (t.bits < v.t.bits or (v.t.signed and !t.signed) or (!v.t.signed and t.signed and t.bits == v.t.bits))) return error.UnsafeImplicitCast;
        return e.resize(v, t);
    }
    fn peer(a: Ty, b: Ty, hint: Ty) !Ty {
        if (hint.k == .optional and (a.k == .nil or b.k == .nil)) return hint;
        if (a.k == .literal and b.k == .literal) return if (hint.k == .int) hint else if (hint.k == .optional) hint.elem() else a;
        if (a.k == .nil and b.k != .nil and b.k != .optional) return b.optionalOf();
        if (b.k == .nil and a.k != .nil and a.k != .optional) return a.optionalOf();
        if (a.k == .literal or a.k == .nil) return b;
        if (b.k == .literal or b.k == .nil) return a;
        if (a.k == .int and b.k == .int) return if (a.bits > b.bits) a else if (b.bits > a.bits) b else if (a.signed == b.signed) a else error.TypeMismatch;
        if (std.meta.eql(a, b)) return a;
        if (a.k == .optional) return a;
        if (b.k == .optional) return b;
        return error.TypeMismatch;
    }
    fn choose(e: *Engine, cond: Str, a: V, b: V, hint: Ty) !V {
        const t = try peer(a.t, b.t, hint);
        if (t.k == .literal and a.n == b.n) return a;
        if (t.k == .literal) return error.NeedsResultType;
        const x = try e.coerce(a, t);
        const y = try e.coerce(b, t);
        if (same(cond, "true") or same(x.s, y.s)) return x;
        if (same(cond, "false")) return y;
        return e.term(t, try e.fmt("(ite {s} {s} {s})", .{ cond, x.s, y.s }));
    }
    fn precedence(s: Str) u8 {
        const groups = [_]Str{ " or ", " and ", " == != < <= > >= ", " & | ^ orelse ", " << >> ", " + - +% -% +| -| ", " * / % *% " };
        for (groups, 1..) |g, i| {
            var it = std.mem.tokenizeScalar(u8, g, ' ');
            while (it.next()) |opname| if (same(opname, s)) return @intCast(i);
        }
        return 0;
    }
    fn compare(e: *Engine, opname: Str, x: V, y: V) !V {
        if (same(opname, "==") or same(opname, "!=")) return e.op(Ty.boolean, if (same(opname, "==")) "=" else "distinct", x.s, y.s);
        if (x.t.k != .int) return error.ExpectedInteger;
        const suffix: Str = if (same(opname, "<")) "lt" else if (same(opname, "<=")) "le" else if (same(opname, ">")) "gt" else "ge";
        return e.op(Ty.boolean, try e.fmt("bv{s}{s}", .{ if (x.t.signed) "s" else "u", suffix }), x.s, y.s);
    }
    fn overflow(e: *Engine, opname: Str, x: V, y: V) !struct { value: V, ok: Str } {
        const t = x.t;
        const wide: Ty = .{ .k = .int, .signed = t.signed, .bits = if (same(opname, "bvmul")) 2 * t.bits else t.bits + 1 };
        const full = try e.op(wide, opname, (try e.resize(x, wide)).s, (try e.resize(y, wide)).s);
        const low = try e.extract(full, t, 0);
        return .{ .value = low, .ok = (try e.op(Ty.boolean, "=", full.s, (try e.resize(low, wide)).s)).s };
    }
    fn limit(e: *Engine, t: Ty, max: bool) !V {
        const bound = @as(i1024, 1) << @intCast(t.bits - @intFromBool(t.signed));
        return e.num(t, if (max) bound - 1 else if (t.signed) -bound else 0);
    }
    fn binary(e: *Engine, f: *Frame, s: Str, a: V, b: V, hint: Ty, site: ?Range) anyerror!V {
        if (a.t.k == .nil and b.t.k == .nil and (same(s, "==") or same(s, "!="))) return V.boolean(if (same(s, "==")) "true" else "false");
        if (same(s, "and") or same(s, "or")) {
            if (a.t.k != .boolean or b.t.k != .boolean) return error.ExpectedBool;
            return e.op(Ty.boolean, s, a.s, b.s);
        }
        if (same(s, "orelse")) {
            if (a.t.k != .optional) return error.ExpectedOptional;
            return e.choose(try e.present(a), try e.extract(a, a.t.elem(), 0), b, a.t.elem());
        }
        // Keep literal-only arithmetic at comptime precision until it meets a typed operand.
        if (a.t.k == .literal and b.t.k == .literal) {
            const x = a.n.?;
            const y = b.n.?;
            if (same(s, "+")) return V.lit(try std.math.add(i1024, x, y));
            if (same(s, "-")) return V.lit(try std.math.sub(i1024, x, y));
            if (same(s, "*")) return V.lit(try std.math.mul(i1024, x, y));
            if (same(s, "/") or same(s, "%")) {
                if (y == 0 or (x == std.math.minInt(i1024) and y == -1)) return error.InvalidDivision;
                return V.lit(if (same(s, "/")) @divTrunc(x, y) else @rem(x, y));
            }
            if (same(s, "&")) return V.lit(x & y);
            if (same(s, "|")) return V.lit(x | y);
            if (same(s, "^")) return V.lit(x ^ y);
            if (same(s, "<<") or same(s, ">>")) {
                const n = std.math.cast(u10, y) orelse return error.InvalidShift;
                if (same(s, ">>")) return V.lit(x >> n);
                const wide = @shlWithOverflow(x, n);
                if (wide[1] != 0) return error.Overflow;
                return V.lit(wide[0]);
            }
            if (precedence(s) == 3) {
                const res = if (same(s, "==")) x == y else if (same(s, "!=")) x != y else if (same(s, "<")) x < y else if (same(s, "<=")) x <= y else if (same(s, ">")) x > y else x >= y;
                return V.boolean(if (res) "true" else "false");
            }
        }
        if (same(s, "<<") or same(s, ">>")) {
            const x = if (a.t.k == .literal) try e.coerce(a, hint) else a;
            if (x.t.k != .int) return error.ExpectedInteger;
            const amt = if (b.t.k == .literal) try e.num(Ty.int(16), b.n.?) else b;
            if (amt.t.k != .int or amt.t.signed) return error.InvalidShift;
            const comparison_width = Ty.int(@max(16, amt.t.bits));
            try e.safe(f, (try e.compare("<", try e.resize(amt, comparison_width), try e.num(comparison_width, x.t.bits))).s);
            return e.op(x.t, if (same(s, "<<")) "bvshl" else if (x.t.signed) "bvashr" else "bvlshr", x.s, (try e.resize(amt, Ty.int(x.t.bits))).s);
        }
        const t = try peer(a.t, b.t, hint);
        const x = try e.coerce(a, t);
        const y = try e.coerce(b, t);
        if (precedence(s) == 3) return e.compare(s, x, y);
        if (t.k != .int) return error.ExpectedInteger;
        const op_name: Str = switch (s[0]) {
            '+' => "bvadd",
            '-' => "bvsub",
            '*' => "bvmul",
            '&' => "bvand",
            '|' => "bvor",
            '^' => "bvxor",
            '/' => if (t.signed) "bvsdiv" else "bvudiv",
            '%' => if (t.signed) "bvsrem" else "bvurem",
            else => return error.UnsupportedOperator,
        };
        if (s[0] == '/' or s[0] == '%') {
            try e.safe(f, (try e.compare("!=", y, try e.num(t, 0))).s);
            if (t.signed) {
                const bad = try e.both((try e.compare("==", x, try e.limit(t, false))).s, (try e.compare("==", y, try e.num(t, -1))).s);
                try e.safe(f, try e.neg(bad));
            }
            if (s[0] == '%' and !t.signed and t.bits > 128 and e.hypotheses.items.len > 0) {
                // Discharge the one-subtraction remainder bound independently. This
                // avoids bit-blasting a 512-bit divider for already reduced addends.
                const diff = try e.op(t, "bvsub", x.s, y.s);
                const small = try e.compare("<", x, y);
                const bound = try e.op(Ty.boolean, "or", small.s, (try e.compare("<", diff, y)).s);
                const lemma = try e.guarded(f.path, bound.s);
                if (try e.proveLemma(lemma)) {
                    if (site != null and e.reference_frame == f) {
                        e.reduced_site = site;
                        e.reduced_width = t.bits;
                    }
                    return e.choose(small.s, x, diff, t);
                }
            }
        }
        if ((s[0] == '+' or s[0] == '-' or s[0] == '*') and (s.len == 1 or s[1] == '|')) {
            const res = try e.overflow(op_name, x, y);
            if (s.len == 1) {
                try e.safe(f, res.ok);
                return res.value;
            }
            const cap = if (t.signed) try e.choose((try e.compare("<", x, try e.num(t, 0))).s, try e.limit(t, false), try e.limit(t, true), t) else try e.limit(t, s[0] == '+');
            return e.choose(res.ok, res.value, cap, t);
        }
        return e.op(t, op_name, x.s, y.s);
    }
    fn present(e: *Engine, v: V) !Str {
        if (v.t.k != .optional) return error.ExpectedOptional;
        return (try e.op(Ty.boolean, "=", (try e.extract(v, Ty.int(1), v.t.width() - 1)).s, "#b1")).s;
    }
    fn eval(e: *Engine, f: *Frame, r: Range, hint: Ty) anyerror!V {
        var c = e.cur(r);
        const v = try e.expr(f, &c, 1, hint);
        if (c.i != c.end) {
            e.where = c.i;
            return error.TrailingExpression;
        }
        return v;
    }
    fn expr(e: *Engine, f: *Frame, c: *Cursor, min_prec: u8, hint: Ty) anyerror!V {
        if (e.depth >= 96) return error.RecursionLimit;
        e.depth += 1;
        defer e.depth -= 1;
        const start = c.i;
        var x = try e.prefix(f, c, hint);
        while (c.i < c.end) {
            if (c.eat("[")) {
                const idx = try e.expr(f, c, 1, .{});
                try c.need("]");
                if (x.t.k == .array and idx.n == null) {
                    x = try e.dynamicIndex(f, x, idx);
                    continue;
                }
                if (x.t.k != .tuple and x.t.k != .array) return error.NotIndexable;
                const n = std.math.cast(u16, idx.n orelse return error.SymbolicIndex) orelse return error.BadIndex;
                if (n >= (if (x.t.k == .tuple) @as(u16, 2) else x.t.len)) return error.BadIndex;
                x = try e.extract(x, if (x.t.k == .tuple and n == 1) Ty.int(1) else x.t.elem(), n * x.t.bits);
                continue;
            }
            const s = c.peek();
            const prec = precedence(s);
            if (prec < min_prec) break;
            c.i += 1;
            const path = f.path;
            if (same(s, "and") or same(s, "or")) {
                if (x.t.k != .boolean) return error.ExpectedBool;
                f.path = try e.both(path, if (same(s, "and")) x.s else try e.neg(x.s));
            } else if (same(s, "orelse")) f.path = try e.both(path, try e.neg(try e.present(x)));
            const rhs_hint = if (x.t.k == .int and (same(s, "<<") or same(s, ">>")))
                Ty.int(if (x.t.bits > 1) std.math.log2_int(u16, x.t.bits - 1) + 1 else 1)
            else if (x.t.k == .int) x.t else if (same(s, "orelse")) x.t.elem() else hint;
            const y = try e.expr(f, c, prec + 1, rhs_hint);
            f.path = path;
            // Only duplicate atomic operands in a generated Zig reference.
            const site: ?Range = if (c.i == start + 3 and same(c.m.at(start + 1), "%")) .{ .start = start, .end = c.i } else null;
            x = try e.binary(f, s, x, y, hint, site);
        }
        return x;
    }
    fn dynamicIndex(e: *Engine, f: *Frame, array: V, idx: V) !V {
        if (idx.t.k != .int or idx.t.signed) return error.BadIndex;
        const t = Ty.int(@max(idx.t.bits, 16));
        const index = try e.resize(idx, t);
        try e.safe(f, (try e.compare("<", index, try e.num(t, array.t.len))).s);
        var value = try e.extract(array, array.t.elem(), 0);
        for (1..array.t.len) |i| {
            const matches = try e.compare("==", index, try e.num(t, i));
            value = try e.choose(matches.s, try e.extract(array, array.t.elem(), @as(u16, @intCast(i)) * array.t.bits), value, array.t.elem());
        }
        return value;
    }
    fn prefix(e: *Engine, f: *Frame, c: *Cursor, hint: Ty) anyerror!V {
        e.where = c.i;
        if (same(c.peek(), "(")) return e.eval(f, try c.group("("), hint);
        const s = try c.take();
        if (same(s, "if")) {
            const testval = try e.eval(f, try c.group("("), .{});
            const mark = f.locals.items.len;
            const cond = if (c.eat("|")) blk: {
                const name = try c.take();
                try c.need("|");
                const q = try e.present(testval);
                try e.bind(f, name, try e.extract(testval, testval.t.elem(), 0));
                break :blk q;
            } else if (testval.t.k == .boolean) testval.s else return error.ExpectedBool;
            const path = f.path;
            f.path = try e.both(path, cond);
            const yes = try e.expr(f, c, 1, hint);
            f.locals.shrinkRetainingCapacity(mark);
            try c.need("else");
            f.path = try e.both(path, try e.neg(cond));
            const no = try e.expr(f, c, 1, hint);
            f.path = path;
            return e.choose(cond, yes, no, hint);
        }
        if (same(s, "switch")) return e.switchExpr(f, c, hint);
        if (same(s, ".") and same(c.peek(), "{")) {
            if (hint.k != .array) return error.NeedsArrayType;
            var elems = e.cur(try c.group("{"));
            var packed_val: ?V = null;
            var n: u16 = 0;
            while (elems.i < elems.end) {
                const v = try e.coerce(try e.expr(f, &elems, 1, hint.elem()), hint.elem());
                n += 1;
                if (n > hint.len) return error.ArrayLength;
                packed_val = if (packed_val) |prev| try e.op(Ty.int(n * hint.bits), "concat", v.s, prev.s) else v;
                if (!elems.eat(",")) break;
            }
            if (elems.i != elems.end or n != hint.len) return error.ArrayLength;
            return V.bv(hint, packed_val.?.s);
        }
        if (same(s, "true") or same(s, "false")) return V.boolean(s);
        if (same(s, "null")) return .{ .t = .{ .k = .nil } };
        if (same(s, "-") or same(s, "-%") or same(s, "~") or same(s, "!")) {
            var v = try e.expr(f, c, 8, hint);
            if (same(s, "!")) {
                if (v.t.k != .boolean) return error.ExpectedBool;
                return V.boolean(try e.neg(v.s));
            }
            if (v.t.k == .literal) {
                if (same(s, "-")) return V.lit(try std.math.negate(v.n.?));
                v = try e.coerce(v, hint);
            }
            if (v.t.k != .int) return error.ExpectedInteger;
            if (same(s, "-")) {
                const bound = try e.limit(v.t, false);
                try e.safe(f, (try e.compare(if (v.t.signed) "!=" else "==", v, bound)).s);
            }
            return e.term(v.t, try e.fmt("({s} {s})", .{ if (same(s, "~")) "bvnot" else "bvneg", v.s }));
        }
        if (s.len > 0 and std.ascii.isDigit(s[0])) return V.lit(try std.fmt.parseInt(i1024, s, 0));
        var name = s;
        while (c.eat(".")) name = try e.fmt("{s}.{s}", .{ name, try c.take() });
        if (same(c.peek(), "(")) return e.call(f, name, try c.group("("), hint);
        if (f.lookup(name)) |v| return v.*;
        if (std.mem.endsWith(u8, name, ".raw")) {
            if (f.lookup(name[0 .. name.len - 4])) |v| return v.*;
        }
        if (builtinType(name)) |t| return .{ .t = .{ .k = .meta }, .meta = t };
        if (e.lookupGlobal(f.scope, name)) |g| {
            var outer: Frame = .{ .scope = g.scope, .path = f.path };
            const t = if (g.ty) |r| try e.typeOf(&outer, r) else Ty{};
            return e.coerce(try e.eval(&outer, g.value, t), t);
        }
        return error.UnknownName;
    }
    fn switchExpr(e: *Engine, f: *Frame, c: *Cursor, hint: Ty) anyerror!V {
        const sel = try e.eval(f, try c.group("("), .{});
        if (sel.t.k != .int) return error.ExpectedInteger;
        var arms = e.cur(try c.group("{"));
        const path = f.path;
        var remaining: Str = "true";
        var result: ?V = null;
        while (arms.i < arms.end) {
            const fallback = arms.eat("else");
            const matches = if (fallback) remaining else blk: {
                const tag = try e.coerce(try e.expr(f, &arms, 1, sel.t), sel.t);
                break :blk (try e.compare("==", sel, tag)).s;
            };
            try arms.need("=>");
            f.path = try e.both(path, try e.both(remaining, matches));
            const v = try e.expr(f, &arms, 1, hint);
            result = if (result) |prev| try e.choose(try e.both(remaining, matches), v, prev, hint) else v;
            remaining = if (fallback) "false" else try e.both(remaining, try e.neg(matches));
            if (!arms.eat(",")) break;
        }
        f.path = path;
        if (arms.i != arms.end) return error.MalformedSwitch;
        if (!same(remaining, "false")) try e.safe(f, try e.neg(remaining));
        return result orelse error.EmptySwitch;
    }
    fn condition(e: *Engine, f: *Frame, r: Range) !Str {
        const v = try e.eval(f, r, Ty.boolean);
        if (v.t.k != .boolean) return error.ExpectedBool;
        return v.s;
    }
    fn call(e: *Engine, f: *Frame, name: Str, args: Range, hint: Ty) anyerror!V {
        var ranges: std.ArrayList(Range) = .empty;
        var p = args.start;
        while (p < args.end) {
            const comma = e.m.find(p, args.end, ",");
            try ranges.append(e.a, .{ .start = p, .end = comma });
            p = comma + 1;
        }
        const rs = ranges.items;
        if (same(name, "std.math.maxInt") or same(name, "std.math.minInt")) {
            if (rs.len != 1) return error.Arity;
            const t = try e.typeOf(f, rs[0]);
            if (t.k != .int) return error.ExpectedInteger;
            return V.lit((try e.limit(t, same(name, "std.math.maxInt"))).n.?);
        }
        if (name.len == 0 or name[0] != '@') {
            if (std.mem.endsWith(u8, name, ".unwrap") and rs.len == 0) {
                if (f.lookup(name[0 .. name.len - 7])) |v| return v.*;
            }
            if (std.mem.lastIndexOfScalar(u8, name, '.')) |dot| {
                const owner = name[0..dot];
                const method = name[dot + 1 ..];
                if (e.lookupGlobal(f.scope, owner)) |g| if (g.brand and rs.len == 1) {
                    var outer: Frame = .{ .scope = g.scope, .path = f.path };
                    const base_t = try e.typeOf(&outer, g.value);
                    const arg_v = try e.coerce(try e.eval(f, rs[0], base_t), base_t);
                    if (same(method, "wrap") or same(method, "makeUnchecked")) return arg_v;
                    if (g.pred) |pred| {
                        var inv: Frame = .{ .scope = g.scope, .path = f.path };
                        try e.bind(&inv, pred.name, arg_v);
                        const ok = try e.condition(&inv, pred.expr);
                        if (same(method, "is")) return V.boolean(ok);
                        if (same(method, "make")) {
                            const opt_t: Ty = .{ .k = .optional, .bits = base_t.bits, .signed = base_t.signed };
                            return e.term(opt_t, try e.fmt("(concat (ite {s} #b1 #b0) {s})", .{ ok, arg_v.s }));
                        }
                    }
                };
            }
            const d = try e.decl(f.scope, name);
            if (d.theorem or rs.len != d.params.len) return error.Arity;
            var child: Frame = .{ .scope = d.scope, .path = f.path };
            for (d.params, rs) |param, r| {
                const is_type = param.ct and param.ty.end == param.ty.start + 1 and same(e.m.at(param.ty.start), "type");
                const t = if (is_type) Ty{} else try e.typeOf(&child, param.ty);
                const v = if (is_type) V{ .t = .{ .k = .meta }, .meta = try e.typeOf(f, r) } else try e.coerce(try e.eval(f, r, t), t);
                if (param.ct and !is_type and v.n == null) return error.NonConcreteComptimeArgument;
                try e.bind(&child, param.name, v);
            }
            try e.remember(d, &child);
            return e.executeFunction(&child, d, true);
        }
        if (same(name, "@as")) {
            if (rs.len != 2) return error.Arity;
            const t = try e.typeOf(f, rs[0]);
            return e.coerce(try e.eval(f, rs[1], t), t);
        }
        if (rs.len == 0) return error.Arity;
        const x = try e.eval(f, rs[0], .{});
        if (rs.len == 2) {
            const y = try e.eval(f, rs[1], x.t);
            if (x.t.k == .literal and y.t.k == .literal) {
                if (same(name, "@min")) return V.lit(@min(x.n.?, y.n.?));
                if (same(name, "@max")) return V.lit(@max(x.n.?, y.n.?));
            }
            const t = try peer(x.t, y.t, hint);
            if (t.k != .int) return error.ExpectedInteger;
            const a = try e.coerce(x, t);
            const b = try e.coerce(y, t);
            if (same(name, "@min") or same(name, "@max")) return e.choose((try e.compare(if (same(name, "@min")) "<" else ">", a, b)).s, a, b, t);
            const op_name: Str = if (same(name, "@addWithOverflow")) "bvadd" else if (same(name, "@subWithOverflow")) "bvsub" else if (same(name, "@mulWithOverflow")) "bvmul" else return error.UnsupportedBuiltin;
            const ov = try e.overflow(op_name, a, b);
            var tuple = t;
            tuple.k = .tuple;
            return e.term(tuple, try e.fmt("(concat (ite {s} #b0 #b1) {s})", .{ ov.ok, ov.value.s }));
        }
        if (rs.len != 1) return error.Arity;
        const t = if (hint.k == .optional) hint.elem() else hint;
        if (same(name, "@intFromBool")) {
            if (x.t.k != .boolean) return error.ExpectedBool;
            return e.term(Ty.int(1), try e.fmt("(ite {s} #b1 #b0)", .{x.s}));
        }
        if (same(name, "@bitCast")) {
            if ((x.t.k != .int and x.t.k != .array) or (t.k != .int and t.k != .array) or x.t.width() != t.width()) return error.InvalidBitCast;
            return V.bv(t, x.s);
        }
        if (same(name, "@truncate") or same(name, "@intCast")) {
            if (t.k != .int) return error.NeedsResultType;
            if (same(name, "@truncate") and x.t.k == .literal) {
                const modulus = @as(i1024, 1) << @intCast(t.bits);
                const low = @mod(x.n.?, modulus);
                return e.num(t, if (t.signed and low >= modulus >> 1) low - modulus else low);
            }
            if (same(name, "@truncate") and (x.t.k != .int or t.bits > x.t.bits)) return error.InvalidTruncate;
            const r = try e.resize(x, t);
            if (same(name, "@intCast") and x.t.k == .int) {
                const wide: Ty = .{ .k = .int, .bits = @max(x.t.bits, t.bits) + 1, .signed = true };
                try e.safe(f, (try e.compare("==", try e.resize(x, wide), try e.resize(r, wide))).s);
            }
            return r;
        }
        if (same(name, "@clz") or same(name, "@ctz")) {
            if (x.t.k != .int) return error.ExpectedInteger;
            const n = x.t.bits;
            const rt = Ty.int(std.math.log2_int(u16, n) + 1);
            var acc = try e.num(rt, n);
            for (0..n) |i| {
                const bit: u16 = @intCast(if (same(name, "@clz")) i else n - 1 - i);
                const set = try e.op(Ty.boolean, "=", (try e.extract(x, Ty.int(1), bit)).s, "#b1");
                acc = try e.choose(set.s, try e.num(rt, n - 1 - i), acc, rt);
            }
            return acc;
        }
        return error.UnsupportedBuiltin;
    }
    fn invariants(e: *Engine, scope: Str, ty: Range) ![]const Global {
        var current_scope = scope;
        var r = ty;
        var list: std.ArrayList(Global) = .empty;
        for (0..96) |_| {
            var c = e.cur(r);
            _ = c.eat("?");
            if (c.i == c.end) return list.items;
            var name = try c.take();
            while (c.eat(".")) name = try e.fmt("{s}.{s}", .{ name, try c.take() });
            if (c.i != c.end) return list.items;
            const g = e.lookupGlobal(current_scope, name) orelse return list.items;
            if (g.pred != null) try list.append(e.a, g);
            r = g.value;
            current_scope = g.scope;
        }
        return error.RecursiveType;
    }
    fn preconditions(e: *Engine, f: *Frame, d: Decl, caller: bool) anyerror!void {
        for (d.params) |p| for (try e.invariants(d.scope, p.ty)) |g| {
            const pred = g.pred.?;
            const raw = f.lookup(p.name).?.*;
            const is_some = if (raw.t.k == .optional) try e.present(raw) else "true";
            const value = if (raw.t.k == .optional) try e.extract(raw, raw.t.elem(), 0) else raw;
            var invariant: Frame = .{ .scope = g.scope, .path = try e.both(f.path, is_some) };
            try e.bind(&invariant, pred.name, value);
            try e.require(f, try e.guarded(is_some, try e.condition(&invariant, pred.expr)), caller);
        };
        for (d.pre) |r| try e.require(f, try e.condition(f, r), caller);
    }
    fn require(e: *Engine, f: *Frame, q: Str, caller: bool) !void {
        if (caller) try e.safe(f, q) else try e.hypotheses.append(e.a, try e.guarded(f.path, q));
        f.path = try e.both(f.path, q);
    }
    fn executeFunction(e: *Engine, f: *Frame, d: Decl, caller: bool) anyerror!V {
        f.ret = try e.typeOf(f, d.ret);
        if (caller) try e.preconditions(f, d, true);
        var c = e.cur(d.body);
        try e.block(f, &c);
        if (!same(f.path, "false")) try e.safe(f, try e.neg(f.path));
        return f.result orelse error.MissingReturn;
    }
    fn block(e: *Engine, f: *Frame, c: *Cursor) anyerror!void {
        const mark = f.locals.items.len;
        defer f.locals.shrinkRetainingCapacity(mark);
        while (c.i < c.end) try e.statement(f, c);
    }
    fn statement(e: *Engine, f: *Frame, c: *Cursor) anyerror!void {
        if (e.depth >= 96) return error.RecursionLimit;
        e.depth += 1;
        defer e.depth -= 1;
        e.where = c.i;
        if (same(c.peek(), "{")) {
            var inner = e.cur(try c.group("{"));
            return e.block(f, &inner);
        }
        if (c.eat("comptime")) {
            if (!same(c.peek(), "{")) return error.UnsupportedComptime;
            try e.statement(f, c);
            return;
        }
        if (c.eat("if")) {
            const testval = try e.eval(f, try c.group("("), .{});
            const mark = f.locals.items.len;
            const cond = if (c.eat("|")) blk: {
                const name = try c.take();
                try c.need("|");
                const q = try e.present(testval);
                try e.bind(f, name, try e.extract(testval, testval.t.elem(), 0));
                break :blk q;
            } else if (testval.t.k == .boolean) testval.s else return error.ExpectedBool;
            const path = f.path;
            f.path = try e.both(path, cond);
            try e.statement(f, c);
            f.locals.shrinkRetainingCapacity(mark);
            const yes = f.path;
            f.path = try e.both(path, try e.neg(cond));
            if (c.eat("else")) try e.statement(f, c);
            f.path = try e.either(yes, f.path);
            return;
        }
        if (c.eat("inline") or same(c.peek(), "for")) {
            try c.need("for");
            const range = try c.group("(");
            const sep = e.m.find(range.start, range.end, "..");
            if (sep == range.end) return error.UnsupportedFor;
            const first = (try e.eval(f, .{ .start = range.start, .end = sep }, .{})).n orelse return error.DynamicRange;
            const last = (try e.eval(f, .{ .start = sep + 1, .end = range.end }, .{})).n orelse return error.DynamicRange;
            if (first < 0 or last < first or last > 65535 or last - first > 256) return error.UnrollLimit;
            try c.need("|");
            const name = try c.take();
            try c.need("|");
            const body = try c.group("{");
            const mark = f.locals.items.len;
            var i = first;
            while (i < last) : (i += 1) {
                try e.bind(f, name, try e.num(Ty.int(64), i));
                var sub = e.cur(body);
                try e.block(f, &sub);
                f.locals.shrinkRetainingCapacity(mark);
            }
            return;
        }
        if (c.eat("while")) {
            const cond = try c.group("(");
            const update = if (c.eat(":")) try c.group("(") else null;
            const body = try c.group("{");
            var done: Str = "false";
            // Paths which still enter after the bound generate a failed safety
            // obligation. A bounded proof never assumes termination.
            for (0..33) |iteration| {
                const q = try e.condition(f, cond);
                done = try e.either(done, try e.both(f.path, try e.neg(q)));
                f.path = try e.both(f.path, q);
                if (iteration == 32) {
                    try e.safe(f, "false");
                    break;
                }
                var sub = e.cur(body);
                try e.block(f, &sub);
                if (update) |r| try e.assign(f, r);
            }
            f.path = done;
            return;
        }
        const start = c.i;
        const end = e.m.find(start, c.end, ";");
        if (end == c.end) return error.MissingSemicolon;
        var sub = e.cur(.{ .start = start, .end = end });
        c.i = end + 1;
        if (sub.eat("return")) {
            if (f.theorem) return error.ReturnInTheorem;
            const v = try e.coerce(try e.eval(f, .{ .start = sub.i, .end = end }, f.ret), f.ret);
            f.result = if (f.result) |prev| try e.choose(f.path, v, prev, f.ret) else v;
            f.path = "false";
            return;
        }
        if (sub.eat("const") or sub.eat("var")) {
            const name = try sub.take();
            const assign_at = e.m.find(sub.i, end, "=");
            const t = if (sub.eat(":")) try e.typeOf(f, .{ .start = sub.i, .end = assign_at }) else Ty{};
            if (t.k == .unknown and sub.i != assign_at) return error.UnsupportedDeclaration;
            if (assign_at >= end) return error.MissingInitializer;
            const v = try e.coerce(try e.eval(f, .{ .start = assign_at + 1, .end = end }, t), t);
            try e.bind(f, name, v);
            return;
        }
        if (same(sub.peek(), "assert") or same(sub.peek(), "assume") or same(sub.peek(), "requires")) {
            if (!f.theorem) return error.UnexpectedProofStatement;
            const keyword = try sub.take();
            const q = try e.condition(f, try sub.group("("));
            if (sub.i != end) return error.TrailingExpression;
            if (same(keyword, "assert")) try e.claims.append(e.a, try e.guarded(f.path, q)) else try e.require(f, q, false);
            return;
        }
        if (sub.eat("@branchHint")) {
            const r = try sub.group("(");
            if (r.end != r.start + 2 or !same(e.m.at(r.start), ".") or sub.i != end) return error.UnsupportedHint;
            return;
        }
        if (sub.eat("@compileError")) {
            _ = try sub.group("(");
            if (sub.i != end) return error.TrailingExpression;
            try e.safe(f, "false");
            return;
        }
        try e.assign(f, .{ .start = start, .end = end });
    }
    fn either(e: *Engine, a: Str, b: Str) !Str {
        if (same(a, "false")) return b;
        if (same(b, "false") or same(a, b)) return a;
        if (same(a, "true") or same(b, "true")) return "true";
        return (try e.op(Ty.boolean, "or", a, b)).s;
    }
    fn assign(e: *Engine, f: *Frame, r: Range) !void {
        var c = e.cur(r);
        const name = try c.take();
        const old = (f.lookup(name) orelse return error.UnknownAssignment).*;
        const operator = try c.take();
        if (operator.len == 0 or operator[operator.len - 1] != '=') return error.UnsupportedAssignment;
        const rhs = try e.eval(f, .{ .start = c.i, .end = c.end }, old.t);
        const v = if (same(operator, "=")) rhs else try e.binary(f, operator[0 .. operator.len - 1], old, rhs, old.t, null);
        (f.lookup(name) orelse return error.UnknownAssignment).* = try e.choose(f.path, try e.coerce(v, old.t), old, old.t);
    }
    fn script(e: *Engine, hyps: []const Str, goal: ?Str) !Str {
        var buf: Bytes = .empty;
        try buf.appendSlice(e.a, "(set-logic QF_BV)\n(set-option :produce-models true)\n");
        try buf.appendSlice(e.a, e.code.items);
        for (hyps) |h| try buf.print(e.a, "(assert {s})\n", .{h});
        if (goal) |q| try buf.print(e.a, "(assert (not {s}))\n", .{q});
        try buf.appendSlice(e.a, "(check-sat)\n");
        return buf.items;
    }
    fn proveLemma(e: *Engine, q: Str) !bool {
        const start = std.Io.Timestamp.now(e.solver.io, .awake);
        const script_bytes = try e.script(&.{}, q);
        const answer = try e.solver.run(script_bytes, false);
        if (e.solver.options.verbose) std.debug.print("{s} remainder bound {s} ({d} ms)\n", .{ e.solver.name, @tagName(answer.tag), start.untilNow(e.solver.io, .awake).toMilliseconds() });
        if (answer.tag != .unsat) return false;
        // Keep every auxiliary certificate alongside the primary query.
        try e.solver.dump(try e.fmt("lemma-{d}", .{e.serial}), script_bytes);
        return true;
    }
    fn remember(e: *Engine, d: Decl, f: *Frame) !void {
        if (!generic(d) or !contracted(d)) return;
        var args: std.ArrayList(V) = .empty;
        var suffix: Bytes = .empty;
        for (d.params) |p| if (p.ct) {
            const v = (f.lookup(p.name) orelse return error.UnknownName).*;
            if (v.t.k == .meta) {
                try suffix.print(e.a, ".{s}", .{try zigType(e, v.meta)});
            } else if (v.n) |n| try suffix.print(e.a, ".{d}", .{n}) else return error.NonConcreteComptimeArgument;
            try args.append(e.a, v);
        };
        for (e.m.instances.items) |use| if (use.decl == d.keyword and same(use.suffix, suffix.items)) return;
        if (e.m.instances.items.len >= 1024) return error.InstantiationLimit;
        const saved = try e.m.a.dupe(V, args.items);
        for (saved) |*v| v.s = try e.m.a.dupe(u8, v.s);
        try e.m.instances.append(e.m.a, .{ .decl = d.keyword, .args = saved, .suffix = try e.m.a.dupe(u8, suffix.items) });
    }
    fn inputs(e: *Engine, d: Decl, f: *Frame) !void {
        var j: usize = 0;
        for (d.params, 0..) |p, i| {
            if (p.ct) {
                const instance = e.instance orelse return error.UninstantiatedComptimeParameter;
                try e.bind(f, p.name, instance.args[j]);
                j += 1;
                continue;
            }
            const t = try e.typeOf(f, p.ty);
            const sym = try e.fmt("arg{d}_{s}", .{ i, try safeName(e.a, p.name) });
            try e.code.print(e.a, "; {s}\n(declare-fun {s} () {s})\n", .{ p.name, sym, try e.sort(t) });
            var v = V.bv(t, sym);
            if (t.k == .optional) {
                // Canonicalize absent payloads so bit-vector equality is optional equality.
                v = try e.choose(try e.present(v), v, try e.coerce(.{ .t = .{ .k = .nil } }, t), t);
            }
            try e.bind(f, p.name, v);
        }
    }
};

const Verdict = struct { status: ObligationStatus, detail: Str = "" };
const Answer = struct { tag: enum { sat, unsat, err }, detail: Str = "" };
const Solver = struct {
    a: Allocator,
    io: std.Io,
    options: VerifyOptions,
    name: Str,
    bin: ?Str = null,
    tmp: Str,
    vac_script: ?Str = null,
    vac_answer: ?Answer = null,
    fn dump(s: *Solver, suffix: Str, bytes: Str) !void {
        const dir = s.options.emit_smt_dir orelse return;
        try std.Io.Dir.cwd().createDirPath(s.io, dir);
        const path = try std.fmt.allocPrint(s.a, "{s}/{s}{s}{s}.smt2", .{ dir, try safeName(s.a, s.name), if (suffix.len == 0) "" else ".", suffix });
        try std.Io.Dir.cwd().writeFile(s.io, .{ .sub_path = path, .data = bytes });
    }
    fn run(s: *Solver, input: Str, model: bool) !Answer {
        const bytes = if (model) try std.mem.concat(s.a, u8, &.{ input, "(get-model)\n" }) else input;
        try std.Io.Dir.cwd().writeFile(s.io, .{ .sub_path = s.tmp, .data = bytes });
        const fixed = s.bin orelse s.options.solver;
        for ([_]Str{ "bitwuzla", "z3" }, 0..) |default, i| {
            if (fixed != null and i != 0) break;
            const bin = fixed orelse default;
            const result = std.process.run(s.a, s.io, .{ .argv = &.{ bin, s.tmp }, .stdout_limit = .limited(8 * 1024 * 1024), .stderr_limit = .limited(65536), .timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(120) } } }) catch |err| {
                if (fixed == null and err == error.FileNotFound) continue;
                return .{ .tag = .err, .detail = @errorName(err) };
            };
            s.bin = bin;
            const output = std.mem.trim(u8, result.stdout, " \r\t\n");
            const line_end = std.mem.indexOfAny(u8, output, "\r\n") orelse output.len;
            const sat = same(output[0..line_end], "sat");
            const unsat = same(output, "unsat");
            // Bitwuzla also uses the conventional competition exit codes 10/20.
            const has_model = std.mem.startsWith(u8, std.mem.trim(u8, output[line_end..], " \r\n\t"), "(") and std.mem.endsWith(u8, output, ")");
            const ok = result.term == .exited and (result.term.exited == 0 or (sat and result.term.exited == 10) or (unsat and result.term.exited == 20));
            if (ok and (sat or unsat) and (if (model) has_model else line_end == output.len) and std.mem.indexOf(u8, output, "(error") == null) return .{ .tag = if (sat) .sat else .unsat, .detail = output };
            return .{ .tag = .err, .detail = try std.fmt.allocPrint(s.a, "{s}: {any}\n{s}\n{s}", .{ bin, result.term, output, result.stderr }) };
        }
        return .{ .tag = .err, .detail = "bitwuzla and z3 unavailable" };
    }
    fn vacuity(s: *Solver, e: *Engine) !?Verdict {
        if (e.hypotheses.items.len == 0) return null;
        if (s.vac_script == null) {
            const start = std.Io.Timestamp.now(s.io, .awake);
            s.vac_script = try e.script(e.hypotheses.items, null);
            s.vac_answer = try s.run(s.vac_script.?, false);
            if (s.options.verbose) std.debug.print("{s} preconditions {s} ({d} ms)\n", .{ s.name, @tagName(s.vac_answer.?.tag), start.untilNow(s.io, .awake).toMilliseconds() });
        }
        const answer = s.vac_answer.?;
        return switch (answer.tag) {
            .sat => null,
            .unsat => Verdict{ .status = .vacuous, .detail = "unsatisfiable preconditions" },
            .err => Verdict{ .status = .solver_error, .detail = answer.detail },
        };
    }
    fn check(s: *Solver, e: *Engine, q: Str, theorem: bool) !Verdict {
        const pre = try s.vacuity(e);
        if (s.vac_script) |script_bytes| try s.dump("vacuity", script_bytes);
        if (pre) |failure| return failure;
        const query = try e.script(if (theorem) &.{} else e.hypotheses.items, q);
        try s.dump("", query);
        const ans = try s.run(query, false);
        switch (ans.tag) {
            .unsat => return .{ .status = .proved },
            .err => return .{ .status = .solver_error, .detail = ans.detail },
            .sat => {
                const m = try s.run(query, true);
                if (m.tag != .sat) return .{ .status = .solver_error, .detail = m.detail };
                try s.dump("", try std.mem.concat(s.a, u8, &.{ query, "(get-model)\n" }));
                return .{ .status = .failed, .detail = m.detail };
            },
        }
    }
};

const Output = struct {
    gpa: Allocator,
    file: Str,
    results: std.ArrayList(ObligationResult) = .empty,
    stats: VerifySummary = .{},
    fn record(out: *Output, e: *Engine, d: Decl, kind: Str, name: Str, v: Verdict, started: std.Io.Timestamp) !void {
        const g = out.gpa;
        const n = try g.dupe(u8, name);
        errdefer g.free(n);
        const file = try g.dupe(u8, out.file);
        errdefer g.free(file);
        const detail = try g.dupe(u8, v.detail);
        errdefer g.free(detail);
        try out.results.append(g, .{ .name = n, .kind = kind, .file = file, .line = d.line, .status = v.status, .detail = detail });
        switch (v.status) {
            .proved => out.stats.proved += 1,
            .failed, .solver_error => out.stats.failed += 1,
            .vacuous => out.stats.vacuous += 1,
            .unsupported => out.stats.unsupported += 1,
        }
        if (e.solver.options.verbose) std.debug.print("{s}:{d} {s} {s} ({d} ms) {s}\n", .{ out.file, d.line, name, @tagName(v.status), started.untilNow(e.solver.io, .awake).toMilliseconds(), v.detail });
    }
    fn proof(out: *Output, e: *Engine, d: Decl, kind: Str, suffix: Str, q: Str, unconditional: bool) !void {
        const started = std.Io.Timestamp.now(e.solver.io, .awake);
        e.solver.name = try obligationName(e, d, suffix);
        const answer = try e.solver.check(e, q, unconditional);
        try out.record(e, d, kind, e.solver.name, answer, started);
    }
    fn obligationName(e: *Engine, d: Decl, suffix: Str) !Str {
        const base = try e.m.join(d.scope, d.name);
        const instance_suffix = if (e.instance) |inst| inst.suffix else "";
        if (d.theorem and same(suffix, "theorem")) return e.fmt("{s}{s}", .{ base, instance_suffix });
        return e.fmt("{s}{s}.{s}", .{ base, instance_suffix, suffix });
    }
    fn postSuffix(e: *Engine, d: Decl, index: usize) !Str {
        return if (d.post.len == 1) "ensures" else e.fmt("ensures-{d}", .{index + 1});
    }
    fn unsupported(out: *Output, e: *Engine, d: Decl, kind: Str, suffix: Str, err: anyerror) !void {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        const loc = if (e.where < e.m.toks.len) e.m.toks[e.where] else Tok{ .s = "<end>", .line = d.line };
        const detail = try e.fmt("{s} at line {d} near '{s}'", .{ @errorName(err), loc.line, loc.s });
        try out.record(e, d, kind, try obligationName(e, d, suffix), .{ .status = .unsupported, .detail = detail }, std.Io.Timestamp.now(e.solver.io, .awake));
    }
    fn verify(out: *Output, e: *Engine, d: Decl) anyerror!void {
        var f: Frame = .{ .scope = d.scope, .theorem = d.theorem };
        try e.inputs(d, &f);
        try e.preconditions(&f, d, false);
        const initial = f.path;
        if (!d.theorem and try e.solver.vacuity(e) != null) {
            for (d.post, 0..) |_, i| try out.proof(e, d, "ensures", try postSuffix(e, d, i), "true", false);
            if (d.ref != null) try out.proof(e, d, "refines", "refines", "true", false);
            if (d.ref == null and d.post.len == 0) try out.proof(e, d, "ub_free", "ub_free", "true", false);
            return;
        }
        if (d.theorem) {
            var c = e.cur(d.body);
            try e.block(&f, &c);
            if (e.claims.items.len == 0) return error.TheoremHasNoAssertions;
            try out.proof(e, d, "theorem", "theorem", try conjunction(e, e.claims.items), true);
        } else {
            const val = try e.executeFunction(&f, d, false);
            f.path = initial;
            for (d.post, 0..) |post, index| {
                // A property may bind its result using the name of an input.
                // Keep bindings and the path local to that postcondition.
                var post_frame = f;
                try e.bind(&post_frame, post.name, val);
                const suffix = try postSuffix(e, d, index);
                const q = e.condition(&post_frame, post.expr) catch |err| {
                    try out.unsupported(e, d, "ensures", suffix, err);
                    continue;
                };
                try out.proof(e, d, "ensures", suffix, q, false);
            }
            if (d.ref) |name| {
                if (refinement(e, &f, d, val, name)) |q| try out.proof(e, d, "refines", "refines", q, false) else |err| try out.unsupported(e, d, "refines", "refines", err);
            }
        }
        if (e.safety.items.len > 0 or (!d.theorem and d.ref == null and d.post.len == 0)) try out.proof(e, d, "ub_free", "ub_free", try conjunction(e, e.safety.items), true);
    }
    fn refinement(e: *Engine, f: *Frame, d: Decl, val: V, name: Str) !Str {
        const ref = try e.decl(d.scope, name);
        if (ref.params.len != d.params.len or ref.theorem) return error.Arity;
        var other: Frame = .{ .scope = ref.scope, .path = f.path };
        for (d.params, ref.params) |p, r| {
            const arg = f.lookup(p.name).?.*;
            const is_type = r.ct and same(e.m.at(r.ty.start), "type");
            const t = if (is_type) Ty{} else try e.typeOf(&other, r.ty);
            if (is_type and arg.t.k != .meta) return error.ExpectedType;
            try e.bind(&other, r.name, try e.coerce(arg, t));
        }
        try e.remember(ref, &other);
        if (e.solver.options.emit_ir_harness != null and !generic(d) and !generic(ref)) {
            for (e.m.toks[ref.body.start..ref.body.end]) |tok| {
                if (same(tok.s, "for") or same(tok.s, "while")) break;
            } else e.reference_frame = &other;
        }
        defer e.reference_frame = null;
        const expected = try e.coerce(try e.executeFunction(&other, ref, true), val.t);
        return (try e.compare("==", val, expected)).s;
    }
    fn conjunction(e: *Engine, items: []const Str) !Str {
        if (items.len == 0) return "true";
        if (items.len == 1) return items[0];
        return e.fmt("(and {s})", .{try std.mem.join(e.a, " ", items)});
    }
};

fn verifyFile(gpa: Allocator, io: std.Io, path: Str, source: [:0]const u8, opts: VerifyOptions, harness: *Bytes, module_index: usize) !VerifySummary {
    var pool = std.heap.ArenaAllocator.init(gpa);
    defer pool.deinit();
    const a = pool.allocator();
    const expanded = try @import("project.zig").expand(a, source);
    var m = try Module.parse(a, expanded.source);
    var out: Output = .{ .gpa = gpa, .file = path };
    errdefer {
        for (out.results.items) |r| {
            gpa.free(r.name);
            gpa.free(r.file);
            gpa.free(r.detail);
        }
        out.results.deinit(gpa);
    }
    for (m.funcs.items) |d| {
        if (contracted(d)) break;
    } else return .{};
    var random: [16]u8 = undefined;
    io.random(&random);
    const tmp = try std.fmt.allocPrint(a, ".zig-verify-{x}.smt2", .{random});
    const temporary = try std.Io.Dir.cwd().createFile(io, tmp, .{ .exclusive = true });
    temporary.close(io);
    defer std.Io.Dir.cwd().deleteFile(io, tmp) catch {};
    var cached = opts.solver;
    for (m.funcs.items) |d| {
        if (contracted(d) and !generic(d)) try verifyDecl(gpa, &m, d, null, io, tmp, opts, &out, &cached);
    }
    // Inlining discovers concrete comptime arguments. Verifying one instance
    // can discover further instances in its own refinement or postcondition.
    var next_use: usize = 0;
    while (next_use < m.instances.items.len) : (next_use += 1) {
        const inst = m.instances.items[next_use];
        for (m.funcs.items) |d| if (d.keyword == inst.decl) {
            try verifyDecl(gpa, &m, d, inst, io, tmp, opts, &out, &cached);
            break;
        };
    }
    for (m.funcs.items) |d| {
        if (!contracted(d) or !generic(d)) continue;
        for (m.instances.items) |inst| {
            if (inst.decl == d.keyword) break;
        } else try verifyDecl(gpa, &m, d, null, io, tmp, opts, &out, &cached);
    }
    if (opts.emit_ir_harness != null) try emitHarness(gpa, io, harness, &m, module_index, path, opts.emit_ir_harness.?);
    out.stats.results = try out.results.toOwnedSlice(gpa);
    return out.stats;
}
fn verifyDecl(gpa: Allocator, m: *Module, d: Decl, inst: ?Instance, io: std.Io, tmp: Str, opts: VerifyOptions, out: *Output, cached: *?Str) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    var solver: Solver = .{ .a = arena.allocator(), .io = io, .options = opts, .name = try m.join(d.scope, d.name), .tmp = tmp, .bin = cached.* };
    var e: Engine = .{ .a = arena.allocator(), .m = m, .solver = &solver, .instance = inst };
    const mark = out.results.items.len;
    out.verify(&e, d) catch |err| {
        if (d.theorem) try out.unsupported(&e, d, "theorem", "theorem", err);
        for (d.post, 0..) |_, i| try out.unsupported(&e, d, "ensures", try Output.postSuffix(&e, d, i), err);
        if (d.ref != null) try out.unsupported(&e, d, "refines", "refines", err);
        if (!d.theorem and d.ref == null and d.post.len == 0) try out.unsupported(&e, d, "ub_free", "ub_free", err);
    };
    if (e.reduced_site) |site| {
        const ref = try e.decl(d.scope, d.ref.?);
        if (site.start >= ref.body.start and site.end <= ref.body.end) {
            for (out.results.items[mark..]) |result| {
                if (result.status != .proved) break;
            } else try m.certificates.append(m.a, .{ .fast = d.keyword, .reference = ref.keyword, .site = site, .bits = e.reduced_width });
        }
    }
    cached.* = solver.bin;
}
pub fn verifySource(gpa: Allocator, io: std.Io, file_path: Str, source: [:0]const u8, options: VerifyOptions) !VerifySummary {
    var harness: Bytes = .empty;
    defer harness.deinit(gpa);
    var result = try verifyFile(gpa, io, file_path, source, options, &harness, 0);
    errdefer result.deinit(gpa);
    if (options.emit_ir_harness) |path| try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = path, .data = harness.items });
    return result;
}
pub fn cmdVerify(gpa: Allocator, io: std.Io, args: []const Str) !u8 {
    var options: VerifyOptions = .{};
    var files: std.ArrayList(Str) = .empty;
    defer files.deinit(gpa);
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const s = args[i];
        if (same(s, "--verbose")) options.verbose = true else if (same(s, "--solver") or same(s, "--emit-smt") or same(s, "--emit-ir-harness")) {
            i += 1;
            if (i == args.len) {
                std.debug.print("missing argument for {s}\n", .{s});
                return 1;
            }
            if (same(s, "--solver")) options.solver = args[i] else if (same(s, "--emit-smt")) options.emit_smt_dir = args[i] else options.emit_ir_harness = args[i];
        } else if (std.mem.startsWith(u8, s, "-")) {
            std.debug.print("unknown verify option {s}\n", .{s});
            return 1;
        } else try files.append(gpa, s);
    }
    if (files.items.len == 0) {
        std.debug.print("usage: zig verify [options] <files...>\n", .{});
        return 1;
    }
    var harness: Bytes = .empty;
    defer harness.deinit(gpa);
    var status: u8 = 0;
    for (files.items, 0..) |path, index| {
        const src = std.Io.Dir.cwd().readFileAllocOptions(io, path, gpa, .limited(64 * 1024 * 1024), .of(u8), 0) catch |err| {
            std.debug.print("{s}: {s}\n", .{ path, @errorName(err) });
            status = 1;
            continue;
        };
        defer gpa.free(src);
        var file_options = options;
        const subdir = if (options.emit_smt_dir != null and files.items.len > 1)
            try std.fmt.allocPrint(gpa, "{s}/{d}-{s}", .{ options.emit_smt_dir.?, index, std.fs.path.basename(path) })
        else
            null;
        defer if (subdir) |sub| gpa.free(sub);
        if (subdir) |sub| file_options.emit_smt_dir = sub;
        var summary = verifyFile(gpa, io, path, src, file_options, &harness, index) catch |err| {
            std.debug.print("{s}: {s}\n", .{ path, @errorName(err) });
            status = 1;
            continue;
        };
        defer summary.deinit(gpa);
        for (summary.results) |r| {
            if (!options.verbose) std.debug.print("{s}:{d}: {s} {s} {s}\n", .{ r.file, r.line, r.name, @tagName(r.status), r.detail });
            if (r.status != .proved) status = 1;
        }
    }
    if (options.emit_ir_harness) |path| std.Io.Dir.cwd().writeFile(io, .{ .sub_path = path, .data = harness.items }) catch |err| {
        std.debug.print("{s}: {s}\n", .{ path, @errorName(err) });
        return 1;
    };
    return status;
}

// Copy declarations into a private namespace so wrappers can also call a private
// spec function. Only declaration syntax is erased; implementation bodies are
// taken byte-for-byte from the input. Split wide values at the C ABI boundary.
const Edit = struct {
    start: usize,
    end: usize,
    text: Str = "",
    fn less(_: void, a: Edit, b: Edit) bool {
        return a.start < b.start;
    }
};
// The IR checker accepts acyclic control flow. A positive integer shifted
// right by a positive constant reaches zero in ceil(width / shift) steps.
// Recognize the induction variable and an independent counter update; preserve
// both statements and their order in the reference-only, straight-line copy.
fn unrolledReference(m: *Module, d: Decl) !?Str {
    var body: Bytes = .empty;
    var offset = m.toks[d.body.start - 1].offset;
    var changed = false;
    for (d.body.start..d.body.end) |i| {
        if (!same(m.at(i), "while") or !same(m.at(i + 1), "(") or same(m.at(i - 1), "inline")) continue;
        var cursor = Cursor{ .m = m, .i = i + 1, .end = d.body.end };
        const cond = try cursor.group("(");
        if (cond.end - cond.start != 3 or !same(m.at(cond.start + 1), ">") or !same(m.at(cond.start + 2), "0")) continue;
        if (!cursor.eat(":") or !same(cursor.peek(), "(")) continue;
        const step = try cursor.group("(");
        if (step.end - step.start != 3 or !same(m.at(step.start), m.at(cond.start)) or !same(m.at(step.start + 1), ">>=")) continue;
        const shift = std.fmt.parseInt(u16, m.at(step.start + 2), 0) catch continue;
        if (shift == 0 or !same(cursor.peek(), "{")) continue;
        const inner = try cursor.group("{");
        if (inner.end - inner.start != 4 or same(m.at(inner.start), m.at(cond.start)) or !same(m.at(inner.start + 1), "+=") or !same(m.at(inner.start + 3), ";")) continue;
        _ = std.fmt.parseInt(u512, m.at(inner.start + 2), 0) catch continue;
        try body.appendSlice(m.a, m.source[offset..m.toks[i].offset]);
        try body.print(m.a, "inline for (0..((@bitSizeOf(@TypeOf({s})) + {d} - 1) / {d})) |_| {{\nif ({s}) {{\n{s}\n{s};\n}}\n}}", .{
            m.at(cond.start), shift, shift, m.slice(cond), m.slice(inner), m.slice(step),
        });
        offset = m.toks[inner.end].offset + 1;
        changed = true;
    }
    if (!changed) return null;
    try body.appendSlice(m.a, m.source[offset .. m.toks[d.body.end].offset + 1]);
    return try std.fmt.allocPrint(m.a, "\ninline fn __verify_unrolled_{d}{s} {s}\n", .{ d.keyword, m.slice(.{ .start = d.keyword + 2, .end = d.ret.end }), body.items });
}
fn emitHarness(g: Allocator, io: std.Io, out: *Bytes, m: *Module, index: usize, source_path: Str, harness_path: Str) !void {
    var has_pair = false;
    for (m.funcs.items) |d| if (d.ref != null) {
        has_pair = true;
        break;
    };
    if (!has_pair) return;
    var e: Engine = .{ .a = m.a, .m = m, .solver = undefined };
    var edits: std.ArrayList(Edit) = .empty;
    var clones: std.AutoHashMapUnmanaged(usize, Str) = .empty;
    for (m.funcs.items) |d| if (d.ref) |name| {
        const target = try e.decl(d.scope, name);
        if (!clones.contains(target.keyword)) if (try unrolledReference(m, target)) |clone| try clones.put(m.a, target.keyword, clone);
    };
    for (m.funcs.items) |d| {
        if (d.theorem) {
            const start = d.keyword - @intFromBool(d.keyword > 0 and same(m.at(d.keyword - 1), "pub"));
            try edits.append(m.a, .{ .start = start, .end = d.body.end + 1 });
            continue;
        }
        var p = d.keyword;
        while (p > 0 and (same(m.at(p - 1), "inline") or same(m.at(p - 1), "pub") or same(m.at(p - 1), "spec"))) {
            p -= 1;
            if (same(m.at(p), "spec")) try edits.append(m.a, .{ .start = p, .end = p + 1 });
        }
        var wrappers: Bytes = .empty;
        if (clones.get(d.keyword)) |clone| try wrappers.appendSlice(m.a, clone);
        for (m.certificates.items) |cert| if (cert.reference == d.keyword) {
            const lhs = m.at(cert.site.start);
            const rhs = m.at(cert.site.end - 1);
            var prefix = m.source[m.toks[d.body.start - 1].offset..m.toks[cert.site.start].offset];
            const start = cert.site.start;
            if (start >= 3 and same(m.at(start - 3), "return") and same(m.at(start - 2), "@intCast") and
                same(m.at(start - 1), "(") and same(m.at(cert.site.end), ")") and same(m.at(cert.site.end + 1), ";"))
            {
                var frame: Frame = .{ .scope = d.scope };
                const ret = try e.typeOf(&frame, d.ret);
                if (ret.k == .int and ret.bits <= cert.bits) {
                    // The accompanying ub_free proof established that this cast
                    // fits. Explicit low bits avoid an LLVM assume intrinsic.
                    prefix = try e.fmt("{s}@truncate(", .{m.source[m.toks[d.body.start - 1].offset..m.toks[start - 2].offset]});
                }
            }
            try wrappers.print(m.a, "\n// Guarded reference specialization. The SMT remainder lemma proves one subtraction suffices.\ninline fn __verify_remainder_{d}{s} {s}(if ({s} < {s}) {s} else {s} -% {s}){s}\n", .{
                cert.fast,                                                                             m.slice(.{ .start = d.keyword + 2, .end = d.ret.end }),
                prefix,                                                                                lhs,
                rhs,                                                                                   lhs,
                lhs,                                                                                   rhs,
                m.source[m.toks[cert.site.end - 1].offset + rhs.len .. m.toks[d.body.end].offset + 1],
            });
        };
        if (d.ref) |name| {
            const target_decl = try e.decl(d.scope, name);
            const prefix = name[0 .. name.len - target_decl.name.len];
            var target = if (clones.contains(target_decl.keyword)) try e.fmt("{s}__verify_unrolled_{d}", .{ prefix, target_decl.keyword }) else name;
            for (m.certificates.items) |cert| if (cert.fast == d.keyword) {
                target = try e.fmt("{s}__verify_remainder_{d}", .{ prefix, d.keyword });
                break;
            };
            // LLVM sees all C inputs. Make both wrappers total outside the
            // source contract domain, including any brand invariants.
            var guard: Bytes = .empty;
            for (d.params) |param| for (try e.invariants(d.scope, param.ty)) |glob| {
                var frame: Frame = .{ .scope = d.scope };
                const ty = try e.typeOf(&frame, param.ty);
                const optional = ty.k == .optional;
                const check = if (optional) try e.fmt("{s} != null and !__verify_pred_{d}({s}.?)", .{ param.name, glob.value.start, param.name }) else try e.fmt("!__verify_pred_{d}({s})", .{ glob.value.start, param.name });
                try guard.print(m.a, "if ({s}) return @import(\"std\").mem.zeroes({s});\n", .{ check, m.slice(d.ret) });
            };
            for (d.pre) |pre| try guard.print(m.a, "if (!({s})) return @import(\"std\").mem.zeroes({s});\n", .{ m.slice(pre), m.slice(d.ret) });
            const signature = m.slice(.{ .start = d.keyword + 2, .end = d.ret.end });
            for ([_]Str{ "ref", "fast" }, [_]Str{ target, d.name }) |side, callee| {
                try wrappers.print(m.a, "\ninline fn __verify_{d}_{s}{s} {{\n{s}return {s}(", .{ d.keyword, side, signature, guard.items, callee });
                for (d.params) |param| try wrappers.print(m.a, "{s}, ", .{param.name});
                try wrappers.appendSlice(m.a, ");\n}\n");
            }
        }
        if (wrappers.items.len != 0) try edits.append(m.a, .{ .start = d.body.end, .end = d.body.end + 1, .text = try e.fmt("}}{s}", .{wrappers.items}) });
        if (d.ret.end < d.body.start - 1) try edits.append(m.a, .{ .start = d.ret.end, .end = d.body.start - 1 });
    }
    for (m.globals.items) |glob| if (glob.brand) {
        try edits.append(m.a, .{ .start = glob.value.start - 3, .end = glob.value.start - 2, .text = "const" });
        if (glob.pred) |p| {
            const helper = try e.fmt(";\ninline fn __verify_pred_{d}({s}: {s}) bool {{return {s};}}\n", .{ glob.value.start, p.name, m.slice(glob.value), m.slice(p.expr) });
            try edits.append(m.a, .{ .start = glob.value.end, .end = p.expr.end + 1, .text = helper });
        }
    };
    const cwd = try std.Io.Dir.cwd().realPathFileAlloc(io, ".", m.a);
    const input_dir = std.fs.path.dirname(source_path) orelse ".";
    const output_dir = std.fs.path.dirname(harness_path) orelse ".";
    for (m.toks, 0..) |t, k| {
        if (!same(t.s, "@import") or !same(m.at(k + 1), "(")) continue;
        const literal = m.at(k + 2);
        if (!std.mem.endsWith(u8, literal, ".zig\"")) continue;
        const orig = try std.zig.string_literal.parseAlloc(m.a, literal);
        const joined = try std.fs.path.join(m.a, &.{ input_dir, orig });
        const relative = try std.fs.path.relativeAlloc(m.a, cwd, null, output_dir, joined);
        try edits.append(m.a, .{ .start = k + 2, .end = k + 3, .text = try std.fmt.allocPrint(m.a, "\"{f}\"", .{std.zig.fmtString(relative)}) });
    }
    std.mem.sort(Edit, edits.items, {}, Edit.less);
    try out.print(g, "const Subject{d} = struct {{\n", .{index});
    var offset: usize = 0;
    for (edits.items) |ed| {
        const start = m.toks[ed.start].offset;
        if (start < offset) continue;
        try out.appendSlice(g, m.source[offset..start]);
        try out.appendSlice(g, ed.text);
        const last = m.toks[ed.end - 1];
        offset = last.offset + last.s.len;
    }
    try out.appendSlice(g, m.source[offset..]);
    try out.appendSlice(g, "\n};\n");
    for (m.funcs.items) |d| {
        if (d.ref == null) continue;
        if (!generic(d)) {
            try emitPair(g, out, m, &e, index, d, null);
            continue;
        }
        var found = false;
        for (m.instances.items) |inst| if (inst.decl == d.keyword) {
            try emitPair(g, out, m, &e, index, d, inst);
            found = true;
        };
        if (!found) return error.HarnessNeedsConcreteInstantiation;
    }
}
fn zigType(e: *Engine, t: Ty) anyerror!Str {
    const scalar = try e.fmt("{s}{d}", .{ if (t.signed) "i" else "u", t.bits });
    return switch (t.k) {
        .int => scalar,
        .optional => e.fmt("?{s}", .{try zigType(e, t.elem())}),
        .array => e.fmt("[{d}]{s}", .{ t.len, scalar }),
        .boolean => "bool",
        else => error.UnsupportedType,
    };
}
fn emitPair(g: Allocator, out: *Bytes, m: *Module, e: *Engine, index: usize, d: Decl, instance: ?Instance) !void {
    var f: Frame = .{ .scope = d.scope };
    var params: Bytes = .empty;
    var args: Bytes = .empty;
    var next_ct: usize = 0;
    for (d.params, 0..) |p, i| {
        if (i > 0) try args.appendSlice(m.a, ", ");
        if (p.ct) {
            const inst = instance orelse return error.HarnessNeedsConcreteInstantiation;
            const arg = inst.args[next_ct];
            next_ct += 1;
            try e.bind(&f, p.name, arg);
            if (arg.t.k == .meta) try args.appendSlice(m.a, try zigType(e, arg.meta)) else try args.print(m.a, "{d}", .{arg.n.?});
            continue;
        }
        const t = try e.typeOf(&f, p.ty);

        if (t.k == .boolean) {
            try params.print(m.a, "a{d}: bool, ", .{i});
            try args.print(m.a, "a{d}", .{i});
            continue;
        }
        const bits = t.width();
        const abi: u16 = if (bits <= 8) 8 else if (bits <= 16) 16 else if (bits <= 32) 32 else 64;
        const limbs = std.math.divCeil(u16, bits, abi) catch unreachable;
        var expr: Bytes = .empty;
        for (0..limbs) |j| {
            try params.print(m.a, "a{d}_{d}: u{d}, ", .{ i, j, abi });
            if (j > 0) try expr.appendSlice(m.a, " | ");
            if (bits >= abi) try expr.print(m.a, "(@as(u{d}, a{d}_{d}) << {d})", .{ bits, i, j, j * abi }) else try expr.print(m.a, "@as(u{d}, @truncate(a{d}_{d}))", .{ bits, i, j });
        }
        if (t.k == .optional) {
            const width = t.elem().width();
            const payload = if (t.inner == .boolean) try e.fmt("(({s}) & 1 != 0)", .{expr.items}) else try e.fmt("@as({s}, @bitCast(@as(u{d}, @truncate({s}))))", .{ try zigType(e, t.elem()), width, expr.items });
            try args.print(m.a, "if (({s}) >> {d} != 0) {s} else null", .{ expr.items, width, payload });
        } else try args.print(m.a, "@bitCast({s})", .{expr.items});
    }
    const rt = try e.typeOf(&f, d.ret);
    const bits = rt.width();
    const chunks = std.math.divCeil(u16, bits, 64) catch unreachable;
    for (0..chunks) |j| for ([_]Str{ "ref", "fast" }) |side| {
        const base = try e.fmt("{s}{s}", .{ try m.join(d.scope, d.name), if (instance) |inst| inst.suffix else "" });
        var symbol: Bytes = .empty;
        if (index != 0) try symbol.print(m.a, "file{d}_", .{index});
        for (base) |ch| {
            if (std.ascii.isAlphanumeric(ch) or ch == '_') try symbol.append(m.a, ch) else if (ch == '.') try symbol.append(m.a, '_') else try symbol.print(m.a, "_{x:0>2}_", .{ch});
        }
        const suffix = if (j == 0) "" else try e.fmt("_part{d}", .{j});
        const ret: Str = if (rt.k == .boolean) "bool" else if (bits <= 8) "u8" else if (bits <= 16) "u16" else if (bits <= 32) "u32" else "u64";
        const invocation = try e.fmt("Subject{d}.{s}({s})", .{ index, try m.join(d.scope, try e.fmt("__verify_{d}_{s}", .{ d.keyword, side })), args.items });
        try out.print(g, "export fn @\"{s}{s}_{s}\"({s}) {s} {{\n    const value = {s};\n", .{ symbol.items, suffix, side, params.items, ret, invocation });
        if (rt.k == .boolean) try out.appendSlice(g, "    return value;\n}\n") else {
            if (rt.k == .optional) {
                const width = rt.elem().width();
                const payload = if (rt.inner == .boolean) "@intFromBool(v)" else try e.fmt("@as(u{d}, @bitCast(v))", .{width});
                try out.print(g, "    const raw: u{d} = if (value) |v| (@as(u{d}, 1) << {d}) | @as(u{d}, {s}) else 0;\n", .{ bits, bits, width, bits, payload });
            } else try out.print(g, "    const raw: u{d} = @bitCast(value);\n", .{bits});
            if (bits <= 64) try out.appendSlice(g, "    return raw;\n}\n") else try out.print(g, "    return @truncate(raw >> {d});\n}}\n", .{j * 64});
        }
    };
}

fn expectProofs(source: [:0]const u8, expected: usize) !void {
    var summary = try verifySource(std.testing.allocator, std.testing.io, "kernel.zig", source, .{ .solver = "z3", .verbose = true });
    defer summary.deinit(std.testing.allocator);
    try std.testing.expectEqual(expected, summary.results.len);
    for (summary.results) |r| try std.testing.expectEqual(ObligationStatus.proved, r.status);
}

test "signextend refines the Guillotine reference over u256" {
    try expectProofs(
        \\pub inline fn signextendRef(ext: u256, value: u256) u256  {
        \\    if (ext >= 31) return value;
        \\    const byte_index: u8 = @intCast(ext);
        \\    const bit_index: u8 = byte_index * 8 + 7;
        \\    const sign_bit_mask = @as(u256, 1) << bit_index;
        \\    const is_negative = (value & sign_bit_mask) != 0;
        \\    const value_mask = (@as(u256, 1) << bit_index) - 1;
        \\    if (is_negative) {
        \\        return value | ~value_mask;
        \\    } else {
        \\        return value & value_mask;
        \\    }
        \\}
        \\pub inline fn signextendFast(ext: u256, value: u256) u256 refines signextendRef {
        \\    if (ext >= 31) return value;
        \\    const byte_index: u8 = @truncate(ext);
        \\    const shift: u8 = 248 - (byte_index << 3);
        \\    const signed: i256 = @bitCast(value << shift);
        \\    return @bitCast(signed >> shift);
        \\}
    , 2);
}

test "sar refines the Guillotine reference over u256" {
    try expectProofs(
        \\pub inline fn sarRef(shift: u256, value: u256) u256  {
        \\    const value_signed: i256 = @bitCast(value);
        \\    if (shift >= 256) {
        \\        return if (value_signed < 0) std.math.maxInt(u256) else 0;
        \\    }
        \\    const shift_amt: u8 = @intCast(shift);
        \\    return @bitCast(value_signed >> shift_amt);
        \\}
        \\pub inline fn sarFast(shift: u256, value: u256) u256 refines sarRef {
        \\    const value_signed: i256 = @bitCast(value);
        \\    const shift_amt: u8 = if (shift >= 255) 255 else @truncate(shift);
        \\    return @bitCast(value_signed >> shift_amt);
        \\}
    , 2);
}

test "byte refines the Guillotine reference over u256" {
    try expectProofs(
        \\pub inline fn byteRef(index: u256, value: u256) u256  {
        \\    if (index >= 32) return 0;
        \\    const byte_index: u8 = @intCast(index);
        \\    const shift_bits: u8 = (31 - byte_index) * 8;
        \\    return (value >> shift_bits) & 0xFF;
        \\}
        \\pub inline fn byteFast(index: u256, value: u256) u256 refines byteRef {
        \\    if (index >= 32) return 0;
        \\    const byte_index: u8 = @truncate(index);
        \\    const shift_bits: u8 = (31 - byte_index) << 3;
        \\    return (value >> shift_bits) & 0xFF;
        \\}
    , 2);
}

test "clz refines the Guillotine reference over u256" {
    try expectProofs(
        \\pub inline fn clzRef(value: u256) u256  {
        \\    if (value == 0) return 256;
        \\    return @as(u256, @clz(value));
        \\}
        \\pub inline fn clzFast(value: u256) u256 refines clzRef {
        \\    return @as(u256, @clz(value));
        \\}
    , 1);
}

test "expGasByteLen refines the Guillotine reference over u256" {
    try expectProofs(
        \\pub inline fn expGasByteLenRef(exp: u256) u32  {
        \\    var byte_size: u32 = 0;
        \\    var temp = exp;
        \\    while (temp > 0) : (temp >>= 8) {
        \\        byte_size += 1;
        \\    }
        \\    return byte_size;
        \\}
        \\pub inline fn expGasByteLenFast(exp: u256) u32 refines expGasByteLenRef {
        \\    return (@as(u32, 263) - @as(u32, @clz(exp))) >> 3;
        \\}
    , 2);
}

test "reduced ADDMOD contracts and nonvacuity" {
    try expectProofs(
        \\pub inline fn addmodRef(a: u256, b: u256, modulus: u256) u256  {
        \\    if (modulus == 0) return 0;
        \\    const sum = @as(u512, a) + @as(u512, b);
        \\    return @intCast(sum % modulus);
        \\}
        \\pub inline fn addmodReduced(a: u256, b: u256, modulus: u256) u256 requires(a < modulus and b < modulus) ensures(|r| r < modulus) refines addmodRef {
        \\    const sum = @addWithOverflow(a, b);
        \\    const difference = @subWithOverflow(sum[0], modulus);
        \\    return if (sum[1] != 0 or difference[1] == 0) difference[0] else sum[0];
        \\}
    , 3);
}

test "alignUp32 contracts" {
    try expectProofs(
        \\pub inline fn alignUp32(n: u32) u32 requires(n <= 0xFFFFFF) ensures(|r| r >= n and r < n + 32 and (r & 31) == 0) {
        \\    return (n + 31) & ~@as(u32, 31);
        \\}
    , 2);
}

test "block stack span with concrete capacity" {
    try expectProofs(
        \\pub inline fn blockEntrySpan(min_stack: u16, max_stack: u16, comptime stack_capacity: u32) u16  {
        \\    comptime {
        \\        if (stack_capacity >= std.math.maxInt(u16)) @compileError("stack_capacity + 1 must fit in u16");
        \\    }
        \\    const needed: u32 = @as(u32, min_stack) + @as(u32, max_stack);
        \\    if (needed > stack_capacity) return 0;
        \\    return @intCast(stack_capacity - needed + 1);
        \\}
        \\pub inline fn blockStackGuardSpanCode(size: u32, min_stack: u16, span: u16) u8  {
        \\    if (size -% @as(u32, min_stack) < @as(u32, span)) {
        \\        @branchHint(.likely);
        \\        return 0;
        \\    }
        \\    return if (size < min_stack) 1 else 2;
        \\}
        \\pub inline fn blockStackGuardRefCode(
        \\    size: u32,
        \\    min_stack: u16,
        \\    max_stack: u16,
        \\    comptime stack_capacity: u32,
        \\) u8  {
        \\    if (size < @as(u32, min_stack)) return 1;
        \\    if (@as(u64, size) + @as(u64, max_stack) > @as(u64, stack_capacity)) return 2;
        \\    return 0;
        \\}
        \\theorem stack(size: u32, lo: u16, hi: u16) {
        \\    const span = blockEntrySpan(lo, hi, 1024);
        \\    assert(blockStackGuardSpanCode(size, lo, span) == blockStackGuardRefCode(size, lo, hi, 1024));
        \\}
    , 2);
}

test "memory bounds with concrete limit" {
    try expectProofs(
        \\pub inline fn checkMemoryBoundsRef(offset: u256, size: u64, comptime memory_limit: u64) bool  {
        \\    const max_usize: u256 = std.math.maxInt(u64);
        \\    if (offset > max_usize) return false;
        \\    const off_u: u64 = @intCast(offset);
        \\    const res = @addWithOverflow(off_u, size);
        \\    if (res[1] != 0) return false;
        \\    return res[0] <= memory_limit;
        \\}
        \\pub inline fn checkMemoryBoundsFast(offset: u256, size: u64, comptime memory_limit: u64) bool  {
        \\    if (size > memory_limit) return false;
        \\    return offset <= @as(u256, memory_limit - size);
        \\}
        \\theorem memory(offset: u256, size: u64) {
        \\    assert(checkMemoryBoundsFast(offset, size, 0xFFFFFF) == checkMemoryBoundsRef(offset, size, 0xFFFFFF));
        \\}
    , 2);
}

test "optional signed gas contract" {
    try expectProofs(
        \\pub inline fn chargeGasChecked(comptime GasType: type, gas_remaining: GasType, cost: u64) ?GasType
        \\    ensures(|r| (r != null) == (gas_remaining >= 0 and cost <= @as(u64,@intCast(gas_remaining))))
        \\    ensures(|r| (r orelse 0) >= 0) {
        \\    if (gas_remaining < 0) return null;
        \\    const available: u64 = @intCast(gas_remaining);
        \\    if (cost > available) return null;
        \\    return gas_remaining - @as(GasType, @intCast(cost));
        \\}
        \\theorem charge(gas: i64, cost: u64) {
        \\    const result = chargeGasChecked(i64, gas, cost);
        \\    const affordable = gas >= 0 and cost <= @as(u64, @intCast(gas));
        \\    assert((result != null) == affordable);
        \\    if (result) |r| {
        \\        assert(r >= 0 and r == gas - @as(i64, @intCast(cost)));
        \\    } else {
        \\        assert((result orelse -1) == -1);
        \\    }
        \\}
    , 5);
}

test "all five fused limb kernels against whole word operations" {
    try expectProofs(
        \\pub const Limbs = [4]u64;
        \\pub const address_limb2_mask: u64 = 0xFFFF_FFFF;
        \\fn toLimbs(word: u256) Limbs  {
        \\    return .{ @truncate(word), @truncate(word >> 64), @truncate(word >> 128), @truncate(word >> 192) };
        \\}
        \\fn fromLimbs(limbs: Limbs) u256  {
        \\    return @as(u256, limbs[0]) | (@as(u256, limbs[1]) << 64) | (@as(u256, limbs[2]) << 128) |
        \\        (@as(u256, limbs[3]) << 192);
        \\}
        \\pub fn maskAddressLimbs(word: Limbs) Limbs  {
        \\    return .{ word[0], word[1], word[2] & address_limb2_mask, 0 };
        \\}
        \\pub fn shlLimbs(word: Limbs, shift: u8) Limbs  {
        \\    const bits: u6 = @truncate(shift);
        \\    // `(limb >> 1) >> (63 - bits)` is `limb >> (64 - bits)`, and 0 when `bits` is 0.
        \\    const back: u6 = 63 - bits;
        \\    const b0 = word[0] << bits;
        \\    const b1 = (word[1] << bits) | ((word[0] >> 1) >> back);
        \\    const b2 = (word[2] << bits) | ((word[1] >> 1) >> back);
        \\    const b3 = (word[3] << bits) | ((word[2] >> 1) >> back);
        \\    const whole_limbs: u2 = @truncate(shift >> 6);
        \\    return switch (whole_limbs) {
        \\        0 => .{ b0, b1, b2, b3 },
        \\        1 => .{ 0, b0, b1, b2 },
        \\        2 => .{ 0, 0, b0, b1 },
        \\        3 => .{ 0, 0, 0, b0 },
        \\    };
        \\}
        \\pub fn shrLimbs(word: Limbs, shift: u8) Limbs  {
        \\    const bits: u6 = @truncate(shift);
        \\    // `(limb << 1) << (63 - bits)` is `limb << (64 - bits)`, and 0 when `bits` is 0.
        \\    const back: u6 = 63 - bits;
        \\    const b0 = (word[0] >> bits) | ((word[1] << 1) << back);
        \\    const b1 = (word[1] >> bits) | ((word[2] << 1) << back);
        \\    const b2 = (word[2] >> bits) | ((word[3] << 1) << back);
        \\    const b3 = word[3] >> bits;
        \\    const whole_limbs: u2 = @truncate(shift >> 6);
        \\    return switch (whole_limbs) {
        \\        0 => .{ b0, b1, b2, b3 },
        \\        1 => .{ b1, b2, b3, 0 },
        \\        2 => .{ b2, b3, 0, 0 },
        \\        3 => .{ b3, 0, 0, 0 },
        \\    };
        \\}
        \\pub fn eqLimbs(top: Limbs, second: Limbs) bool  {
        \\    const difference = (top[0] ^ second[0]) | (top[1] ^ second[1]) |
        \\        (top[2] ^ second[2]) | (top[3] ^ second[3]);
        \\    return difference == 0;
        \\}
        \\pub fn ltLimbs(top: Limbs, second: Limbs) bool  {
        \\    var borrow: u1 = 0;
        \\    inline for (0..4) |index| {
        \\        const first = @subWithOverflow(top[index], second[index]);
        \\        const rest = @subWithOverflow(first[0], @as(u64, borrow));
        \\        borrow = first[1] | rest[1];
        \\    }
        \\    return borrow == 1;
        \\}
        \\theorem mask(x: u256) { assert(fromLimbs(maskAddressLimbs(toLimbs(x))) == (x & ((@as(u256, 1) << 160) - 1))); }
        \\theorem shl(x: u256, n: u8) { assert(fromLimbs(shlLimbs(toLimbs(x), n)) == x << n); }
        \\theorem shr(x: u256, n: u8) { assert(fromLimbs(shrLimbs(toLimbs(x), n)) == x >> n); }
        \\theorem eq_words(x: u256, y: u256) { assert(eqLimbs(toLimbs(x), toLimbs(y)) == (x == y)); }
        \\theorem lt_words(x: u256, y: u256) { assert(ltLimbs(toLimbs(x), toLimbs(y)) == (x < y)); }
    , 10);
}

test "off-by-one sign extension produces a concrete counterexample" {
    var r = try verifySource(std.testing.allocator, std.testing.io, "bug.zig",
        \\spec fn signextendRef(ext: u256, value: u256) u256 {
        \\    if (ext >= 31) return value;
        \\    const shift: u8 = 248 - (@as(u8, @truncate(ext)) << 3);
        \\    return @bitCast(@as(i256, @bitCast(value << shift)) >> shift);
        \\}
        \\fn signextendBuggy(ext: u256, value: u256) u256 refines signextendRef {
        \\    if (ext >= 30) return value;
        \\    return signextendRef(ext, value);
        \\}
    , .{ .solver = "z3" });
    defer r.deinit(std.testing.allocator);
    try std.testing.expectEqual(ObligationStatus.failed, r.results[0].status);
    try std.testing.expect(std.mem.indexOf(u8, r.results[0].detail, "arg0") != null);
}
test "contradictory requires cannot prove a postcondition" {
    var r = try verifySource(std.testing.allocator, std.testing.io, "empty.zig", "fn impossible(x: u32) u32 requires(x > 10 and x < 5) ensures(|r| r == x) { return x; }", .{ .solver = "z3" });
    defer r.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 1), r.vacuous);
}

test "refined brands, scoped constants and signed arithmetic" {
    try expectProofs(
        \\const limit: i8 = 100;
        \\const Domain = struct {
        \\    const limit: i8 = 10;
        \\    pub brand Delta = i8 where (v) => v >= -limit and v <= limit;
        \\    fn shift(d: Delta) i8 ensures(|r| r >= -11 and r <= 9) { return d - 1; }
        \\};
        \\theorem saturate(x: i8, y: i8) {
        \\    const sum: i16 = @as(i16, x) + y;
        \\    const diff: i16 = @as(i16, x) - y;
        \\    assert(x +| y == @max(@as(i16,-128), @min(sum, @as(i16,127))));
        \\    assert(x -| y == @max(@as(i16,-128), @min(diff, @as(i16,127))));
        \\    const mul = @mulWithOverflow(x, y);
        \\    const product: i16 = @as(i16,x) * y;
        \\    assert(mul[1] == @intFromBool(product > 127 or product < -128));
        \\    assert(mul[0] == x *% y);
        \\}
    , 4);
}

test "ctz, signed div and remainder, minInt and optional expression capture" {
    try expectProofs(
        \\fn trailing(x: u8) u4 {
        \\    var n: u4 = 0;
        \\    inline for (0..8) |i| {
        \\        if (((x >> i) & 1) != 0) return n;
        \\        n += 1;
        \\    }
        \\    return n;
        \\}
        \\theorem counts(x: u8) { assert(@ctz(x) == trailing(x)); }
        \\theorem signed(x: i8, y: i8) {
        \\    requires(y != 0 and !(x == std.math.minInt(i8) and y == -1));
        \\    assert((x / y) *% y +% (x % y) == x);
        \\}
        \\fn pick(x: ?i64) i64 { return if (x) |v| v else -1; }
        \\theorem optional(x: ?i64) { assert((x orelse -1) == pick(x)); }
    , 5);
}

test "generic contracts checked for each reachable concrete instantiation" {
    try expectProofs(
        \\spec fn original(comptime T: type, x: T, comptime k: T) T { return x +% k; }
        \\fn offset(comptime T: type, x: T, comptime k: T) T
        \\    ensures(|r| r -% k == x) refines original {return k +% x;}
        \\theorem small(x: u8) { assert(offset(u8, x, 2) == x +% 2); }
        \\theorem large(x: i64) { assert(offset(i64, x, -3) == x -% 3); }
    , 6);
}

test "reject checked overflow, division by zero, bad casts and overlong loops" {
    const src =
        \\fn inc(x: u8) u8 ensures(|r| r == x +% 1) { return x + 1; }
        \\fn narrow(x: i64) u8 ensures(|r| r == @as(u8,@truncate(x))) { return @intCast(x); }
        \\fn div(x:u8,y:u8) u8 ensures(|r| r == x / y) {return x / y;}
        \\fn infinite(x:u8) u8 ensures(|r| r == x) { while (true) {} return x; }
    ;
    var r = try verifySource(std.testing.allocator, std.testing.io, "ub.zig", src, .{ .solver = "z3" });
    defer r.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 4), r.failed);
    for (r.results) |result| if (result.status == .failed) try std.testing.expectEqualStrings("ub_free", result.kind);
}

test "later assumptions cannot hide an earlier false assertion" {
    var r = try verifySource(std.testing.allocator, std.testing.io, "order.zig", "theorem ordering(x: bool) { assert(x); assume(x); }", .{ .solver = "z3" });
    defer r.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 1), r.failed);
}
test "unsupported operations and missing solver are distinct outcomes" {
    const a = std.testing.allocator;
    const io = std.testing.io;
    var r = try verifySource(a, io, "mixed.zig", "theorem x(a: u8) { assert(@popCount(a) == 8); } theorem y(a: u8) { assert(a == a); }", .{ .solver = "./absent-verifier-test-solver" });
    defer r.deinit(a);
    try std.testing.expectEqual(ObligationStatus.unsupported, r.results[0].status);
    try std.testing.expectEqual(ObligationStatus.solver_error, r.results[1].status);
}

test "CLI writes replayable SMT queries and compilable C ABI exports" {
    const a = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    const dir = try tmp.dir.realPathFileAlloc(io, ".", mem);
    const file = try std.fs.path.join(mem, &.{ dir, "subject.zig" });
    const harness = try std.fs.path.join(mem, &.{ dir, "exports.zig" });
    const llvm = try std.fs.path.join(mem, &.{ dir, "exports.ll" });
    try tmp.dir.writeFile(io, .{ .sub_path = "subject.zig", .data =
        \\const Spec = struct { spec fn id(x: u256) u256 {return x;} };
        \\pub fn identity(x: u256) u256 requires(x != 0) refines Spec.id {return x | 0;}
        \\spec fn impl(comptime T: type, x:T) T { return x; }
        \\fn genericId(comptime T: type, x:T) T refines impl { return x; }
        \\theorem instantiate(x:u64) {assert(genericId(u64,x) == x);}
        \\spec fn countRef(v:u16) u16 {
        \\    var temp = v;
        \\    var count:u16=0;
        \\    while (temp > 0) : (temp >>= 1) { count += 1; }
        \\    return count;
        \\}
        \\fn countFast(v:u16) u16 refines countRef {return @as(u16,16)-@as(u16,@clz(v));}
        \\spec fn remRef(x:u8,m:u8) u8 {
        \\    const lhs: u256 = @as(u256,x) + 8;
        \\    const rhs: u256 = m;
        \\    return @intCast(lhs % rhs);
        \\}
        \\fn reduced(x:u8,m:u8) u8 requires(x < m and m > 8) refines remRef {
        \\    const sum = @as(u16,x) + 8;
        \\    return @intCast(if(sum < m) sum else sum - m);
        \\}
    });
    try std.testing.expectEqual(@as(u8, 0), try cmdVerify(a, io, &.{ "--solver", "z3", "--emit-smt", dir, "--emit-ir-harness", harness, file }));
    for ([_]Str{ "identity.refines.smt2", "identity.refines.vacuity.smt2" }, [_]Str{ "unsat", "sat" }) |s, want| {
        const path = try std.fs.path.join(mem, &.{ dir, s });
        const run = try std.process.run(mem, io, .{ .argv = &.{ "z3", path } });
        try std.testing.expectEqualStrings(want, std.mem.trim(u8, run.stdout, "\r\n "));
        try std.testing.expect(run.term == .exited and run.term.exited == 0);
    }
    const run = try std.process.run(mem, io, .{ .argv = &.{ "zig", "build-obj", "-OReleaseFast", "-fno-emit-bin", try std.fmt.allocPrint(mem, "-femit-llvm-ir={s}", .{llvm}), harness } });
    if (run.term != .exited or run.term.exited != 0) {
        std.debug.print("{s}\n", .{run.stderr});
        return error.HarnessCompileFailed;
    }
    const generated = try tmp.dir.readFileAlloc(io, "exports.zig", mem, .limited(4 * 1024 * 1024));
    try std.testing.expect(std.mem.indexOf(u8, generated, "return __verify_unrolled_") != null);
    try std.testing.expect(std.mem.indexOf(u8, generated, "return __verify_remainder_") != null);
    const ir = try tmp.dir.readFileAlloc(io, "exports.ll", mem, .limited(4 * 1024 * 1024));
    for ([_]Str{ "@identity_ref", "@identity_fast", "@identity_part1_ref", "@identity_part1_fast", "@identity_part3_ref", "@identity_part3_fast" }) |sym|
        try std.testing.expect(std.mem.indexOf(u8, ir, sym) != null);
    try tmp.dir.writeFile(io, .{ .sub_path = "subject.zig", .data = "theorem no(x: bool) { assert(x); }" });
    try std.testing.expectEqual(@as(u8, 1), try cmdVerify(a, io, &.{ "--solver", "z3", file }));
}

test "qualified brand aliases, array indices and optional payloads" {
    try expectProofs(
        \\const Index = struct { pub brand Slot = u8 where (x) => x < 4; };
        \\const Alias = Index.Slot;
        \\fn read(a: [4]u8, i: Alias) u8 ensures(|r| r == a[i]) {return a[i];}
        \\fn head(a: ?[4]u8) ?u8 {
        \\    if (a) |v| {return v[0];}
        \\    return null;
        \\}
        \\theorem opts(a: ?[4]u8, b: ?bool) {
        \\    if (a) |v| {assert(head(a) == v[0]);} else {assert(head(a) == null);}
        \\    if (b) |v| {assert((b orelse !v) == v);}
        \\}
    , 3);
}

test "independent postconditions and unsupported or empty domains" {
    var r = try verifySource(std.testing.allocator, std.testing.io, "properties.zig",
        \\fn check(x:u8) u8 ensures(|r| @popCount(r) == 0) ensures(|r| r == x) {return x;}
        \\fn empty(x:u8) u8 requires(x < 0) ensures(|r| r == x) {return @unknown(x);}
        \\spec fn restricted(x:u8) u8 requires(x < 10) {return x;}
        \\fn all(x:u8) u8 refines restricted {return x;}
    , .{ .solver = "z3" });
    defer r.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 1), r.unsupported);
    try std.testing.expectEqual(@as(usize, 1), r.vacuous);
    try std.testing.expectEqual(@as(usize, 1), r.failed);
    try std.testing.expectEqual(@as(usize, 3), r.proved);
}

test "pointer qualifiers and contextual field names cannot hide container obligations" {
    var r = try verifySource(std.testing.allocator, std.testing.io, "context.zig",
        \\const requires = u8;
        \\fn plain() requires { return 0; }
        \\const Container = struct {
        \\    pointer: *const u8 = undefined,
        \\    brand: u8 = 0,
        \\    theorem visible(x: bool) { assert(x); }
        \\    const sentinel = 0;
        \\};
    , .{ .solver = "z3" });
    defer r.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 1), r.results.len);
    try std.testing.expectEqualStrings("Container.visible", r.results[0].name);
    try std.testing.expectEqual(ObligationStatus.failed, r.results[0].status);
}

test "project type bound constrains proof inputs and rejects a weaker bound" {
    try expectProofs(
        \\pub bounded Slot = u8 <= 15;
        \\fn fits(x: Slot) u8 ensures(|r| r < 16) { return x; }
    , 1);
    var bad = try verifySource(std.testing.allocator, std.testing.io, "slot.zig",
        \\pub bounded Slot = u8 <= 16;
        \\fn fits(x: Slot) u8 ensures(|r| r < 16) { return x; }
    , .{ .solver = "z3" });
    defer bad.deinit(std.testing.allocator);
    try std.testing.expectEqual(1, bad.results.len);
    try std.testing.expectEqual(ObligationStatus.failed, bad.results[0].status);
}
