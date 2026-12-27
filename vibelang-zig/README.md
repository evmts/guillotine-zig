# VibeLang Zig pilot for guillotine-zig

The [manifest](../vibelang-zig.json) describes 2 regions on [the baseline](https://github.com/evmts/guillotine-zig/tree/88771fb2de634b7db5a481d43708d0809c2adda5). Each declaration expands into the existing Zig at the specified lines. This is an opt-in experiment. The ordinary build still uses the tracked Zig directly.

## Reproduce

Use Python 3.9+ and a checkout of [VibeLang Zig at 41eb0f7f](https://github.com/smithersai/vibelang-zig/tree/41eb0f7f1dfc2427eae6dc1be5583203c5cd0396). Access to the toolkit is required. Set `KIT` to that checkout and run these commands at the root of this project.

```sh
export PYTHONPATH="$KIT"
python3 -m vibelang_zig check vibelang-zig.json
python3 -m vibelang_zig recover vibelang-zig.json
python3 -m vibelang_zig render vibelang-zig.json src/guillotine/root.zig | cmp - src/guillotine/root.zig
(cd "$KIT" && npm ci --ignore-scripts)
python3 -m vibelang_zig measure vibelang-zig.json | node "$KIT/count.cjs"
```

## Evidence

- `src/guillotine/root.zig` passed Zig 0.17.1 `ast-check`.

Both forward and reverse passes reproduced the sampled code byte for byte. A repeat pass gave the same declarations. The checks cover syntax and generation. Run the normal project tests before switching a build to generated code.

| o200k_base tokens | Raw | Without source comments |
| --- | ---: | ---: |
| Original regions | 294 | 294 |
| Unique declaration files | 172 | 172 |
| Project manifest | 133 | 133 |

The authored input including the manifest uses **11 more tokens**. Counts use js-tiktoken 1.0.21. They exclude these notes, tooling, prompts and generated output. Checking both representations into this branch increases repository size.

## Checks and next test

- Forms with uniqueness checks — None, ordered expectations may repeat.
- Reference checks — No cross-form links declared.

Run the fork tests for line-preserving lowering. The line checks compare expected expansion output. They do not discharge the statements inside quoted theorems.

To roll back the experiment, remove `vibelang-zig.json` and this pilot directory. No project build changes are needed.

## Native compiler extension

This branch also runs a VibeLang Zig registry before both DSL lowering and SMT translation. The registration lives in `src/guillotine/project.zig`. The vendored `host.zig` matches the toolkit at the revision above except for its provenance comment and the standalone test import.

```zig
pub bounded Slot = u8 <= 15;
fn fits(x: Slot) u8 ensures(|r| r < 16) { return x; }
```

The plugin translates the first line into `pub brand Slot = u8 where (value) => value <= 15;`. The existing compiler and verifier then see the same predicate. Changing 15 to 16 makes the postcondition false. The verifier test requires that counterexample.

Use stock Zig 0.17.1 and Z3 on PATH. Run `zig test src/guillotine/root.zig` to exercise the compiler frontend, verifier and generated IR harness. The tests cover pure Zig, ZON, lexical boundaries, malformed bounds, line preservation and a deliberately false contract. A complete compiler bootstrap and end-to-end EVM run remain separate checks.

The token table above measures the reversible test expectations only. It excludes the shared compiler host, plugin implementation and tests. The native extension is an integration experiment.
