# Guillotine DSL

This fork of Zig 0.17.1 accepts a small set of extra declarations, lints source files, and proves
contracts with an SMT solver. The extra syntax lowers to plain Zig before parsing. Files that don't
use it compile unchanged.

| Command | Purpose |
| --- | --- |
| `zig dsl-check <file-or-directory>...` | Lint files and check their syntax |
| `zig dsl-expand [--strict] <file>` | Print the lowered Zig |
| `zig verify [options] <files...>` | Prove contracts and theorems |

[`src/guillotine/docs_test.zig`](../src/guillotine/docs_test.zig) runs every example on this page.

## Lint source files

`zig dsl-check` searches directories recursively for `.zig` files. It writes one line per problem to
stderr and exits with status 1, or prints nothing and exits with status 0. A missing file, or a
directory without `.zig` files, is also a problem.

For example, save this as `half.zig`:

```zig rejected
const std = @import("std");

fn half(x: u32) u32 {
    std.debug.assert(x % 2 == 0);
    if (x == 0) unreachable;
    return x / 2;
}

fn load() void {
    read() catch {};
}
```

`zig dsl-check half.zig` prints:

```text
half.zig:4:5: error [std.debug.assert]: std.debug.assert is forbidden; validate and return an error
half.zig:5:17: error [unreachable]: unreachable is forbidden; handle the case or return an error
half.zig:10:18: error [empty_catch]: empty catch swallows the error; handle or propagate it
```

The other rules are `panic`, `std.debug.print`, `swallowed_catch` for a placeholder such as
`catch null`, and `not_implemented` for `error.NotImplemented`.

The rules skip `test` blocks and any line that contains `// @allow-tigerstyle`:

```zig accepted
fn checked(x: u8) u8 {
    if (x == 0) unreachable; // @allow-tigerstyle: the caller rejects zero
    return x;
}

test {
    unreachable;
}
```

The compiler doesn't apply these rules by default. To turn a violation into a compile error, put
`// @guillotine-strict` on a line of its own within the first 20 lines of the file.

## Declare a brand

A brand is a distinct type around an integer. Without a predicate it has `wrap` and `unwrap`.

```zig expand
pub brand GasCost = u64;
```

`zig dsl-expand` prints one line, wrapped here:

```zig lowered
pub const GasCost = struct {
    raw: u64,
    pub inline fn wrap(v: u64) @This() { return .{ .raw = v }; }
    pub inline fn unwrap(self: @This()) u64 { return self.raw; }
};
```

With a predicate, `make` returns `null` for a value that fails it. `makeUnchecked` skips the check.

```zig accepted
pub brand ByteIndex = u8 where (index) => index < 32;

fn byteIndex(value: u8) ?ByteIndex {
    return ByteIndex.make(value);
}
```

Lowering never moves code to another line, so compiler errors point at your source.

## Prove a contract

Put `requires`, `ensures`, and `refines` between the return type and the body. `spec fn` defines a
reference function, and `theorem` states a property.

```zig proved
fn alignUp32(n: u32) u32 requires(n <= 0xFFFFFF) ensures(|r| r >= n and (r & 31) == 0) {
    return (n + 31) & ~@as(u32, 31);
}

spec fn lowBitsReference(x: u32) u32 {
    return x % 32;
}

fn lowBits(x: u32) u32 refines lowBitsReference {
    return x & 31;
}

theorem double(x: u8) {
    assert(@as(u16, x) + x == @as(u16, x) * 2);
}
```

The compiler type-checks contracts and doesn't evaluate them at run time. `zig verify` proves them
for every input. It prints one line per obligation to stderr and exits with status 0 only when every
obligation is `proved`.

This contract is false for `x == 0`, so its status is `failed` and `zig verify` exits with status 1:

```zig failed
fn increment(x: u32) u32 requires(x < 100) ensures(|r| r > 1) {
    return x + 1;
}
```

A precondition that no input satisfies proves nothing. Its status is `vacuous`:

```zig vacuous
fn impossible(x: u32) u32 requires(x > 10 and x < 5) ensures(|r| r == x) {
    return x;
}
```

The other statuses are `unsupported`, for code outside the verifier's integer subset, and
`solver_error`.

`zig verify` runs `bitwuzla` or `z3` from your `PATH`. It takes these options:

| Option | Effect |
| --- | --- |
| `--solver <path>` | Use this solver |
| `--emit-smt <directory>` | Write each SMT query so you can replay it |
| `--emit-ir-harness <file>` | Write a Zig file that exports each function and its reference over the C ABI |
| `--verbose` | Print each query result as it finishes |

## Write opcode handlers

`opcode` and `fusion` declare Guillotine instruction handlers. They lower to functions that use the
names `FrameType`, `Dispatch`, `WordType`, `handler_abi`, and `N`, so the file must declare them.
The tests in [`src/guillotine/root.zig`](../src/guillotine/root.zig) show every handler form.

## Run the tests

The suite needs Zig 0.17.1 and `z3` on your `PATH`:

```sh
zig build test-guillotine-dsl
```
