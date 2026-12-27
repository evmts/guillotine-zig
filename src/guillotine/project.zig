//! One-line nominal types for unsigned quantities with an inclusive maximum.
const std = @import("std");
const host = @import("host.zig");

// This registry owns contextual type forms of the shape keyword Name = ...
// Extensions lower to existing brand syntax so that SMT and AstGen agree.
const forms = [_]host.Plugin{.{ .keyword = "bounded", .expand = expandBound }};
const Types = host.Host(&forms);

pub fn isTypeForm(text: []const u8) bool {
    for (forms) |form| if (std.mem.eql(u8, text, form.keyword)) return true;
    return false;
}

pub fn mentioned(source: []const u8) bool {
    for (forms) |form| if (std.mem.find(u8, source, form.keyword) != null) return true;
    return false;
}

pub fn expand(gpa: std.mem.Allocator, source: [:0]const u8) !host.Result {
    if (!mentioned(source)) return .{ .source = source, .changes = &.{} };
    return Types.lower(gpa, source);
}

fn expandBound(scratch: std.mem.Allocator, source: [:0]const u8, cursor: *std.zig.Tokenizer) !?[]const u8 {
    const start = cursor.index;
    const name = cursor.next();
    if (name.tag != .identifier) return null;
    if (cursor.next().tag != .equal) return null;
    const base = cursor.next().loc;
    const ty = source[base.start..base.end];
    const max: u64 = inline for (.{ u8, u16, u32, u64 }) |T| {
        if (std.mem.eql(u8, ty, @typeName(T))) break std.math.maxInt(T);
    } else return error.UnsupportedBrandType;
    if (cursor.next().tag != .angle_bracket_left_equal) return error.ExpectedUpperBound;
    const bound = cursor.next().loc;
    const digits = source[bound.start..bound.end];
    if (digits.len == 0 or (digits.len > 1 and digits[0] == '0')) return error.InvalidBound;
    for (digits) |ch| if (!std.ascii.isDigit(ch)) return error.InvalidBound;
    const limit = std.fmt.parseInt(u64, digits, 10) catch return error.InvalidBound;
    if (limit > max) return error.InvalidBound;
    if (cursor.next().tag != .semicolon) return error.ExpectedSemicolon;
    if (std.mem.indexOfScalar(u8, source[start..cursor.index], '\n') != null) return error.MultilineBrand;
    return std.fmt.allocPrint(scratch, "brand {s} = {s} where (value) => value <= {s};", .{ source[name.loc.start..name.loc.end], ty, digits }) catch return error.OutOfMemory;
}
