# PyAnTT

A small, statically analyzed subset of Python whose function contracts are
translated into proof obligations and checked by
[AnTT](https://github.com/anthropics/rattle/tree/main/antt), the dependent
type theory / proof assistant from Anthropic's Rattle project.

PyAnTT is an independent frontend: it parses Python with `ast`, never
imports or executes the analyzed module, and generates `.antt` files that
AnTT checks.

## Status

Research preview. See [`.plans/pyantt.md`](.plans/pyantt.md) for the
original plan, [`.plans/roadmap.md`](.plans/roadmap.md) for the feature
roadmap, and [docs/architecture.md](docs/architecture.md) for the
research findings.

## Requirements

- Python >= 3.10, [uv](https://docs.astral.sh/uv/)
- AnTT: either your own checkout of
  [anthropics/rattle](https://github.com/anthropics/rattle) (`antt/` with
  `lib/` and a built `target/release/antt`), or the copy bundled at
  `~/.local/share/pyantt/` (`lib/` + `bin/antt`). Point PyAnTT at your
  own checkout with `ANTT_HOME` / `ANTT_BIN` (or `--antt-home` /
  `--antt-bin`); without them the bundled copy is used.

## Usage

```sh
uv sync
uv run pyantt check examples/increment.py
uv run pyantt emit examples/increment.py -o /tmp/out   # just generate .antt
uv run pyantt check examples/ -o build/pyantt        # a whole directory
```

`check` exits 0 when every contract is proved, 1 when AnTT rejects an
obligation, 2 on usage/parse errors. `--keep` preserves the temporary AnTT
project for inspection; `-o/--output` writes it to a directory (which is
cleaned of stale `.antt` files first). `check` also forwards
`--allow-holes`, `--goals`, `--step-limit N` and `-j N` to `antt check`.

### Manual proofs

When a true contract is beyond `omega`/`grind`, the emitted `.antt` files
can be finished by hand — the Rattle open-goal workflow:

```sh
uv run pyantt emit prog.py -o build/          # or: check prog.py --holes -o build/
$EDITOR build/src/prog.antt                   # replace `first_of (...)` with
                                              # `?<fn>_spec` or a proof term
uv run pyantt check --project build --allow-holes --goals
```

`check --project DIR` re-checks an already-emitted project without
regenerating it (re-emitting would wipe the edits). Under `--allow-holes`
a `?name` hole is **admitted by signature** — it says "checkable, with
this open goal", not "verified"; strict `check` (no flags) still rejects
holes and remains the gate. `--goals` prints each hole's context and
`⊢ goal`; fill a hole with any AnTT proof term (`omega (linear)`,
`grind (linear)`, `tt`, a `let` script) and strict check accepts it.
`--holes` on `check`/`emit` writes every spec as `?<spec>` up front —
the all-manual mode.

## Syntax

```python
import pyantt as pr

v = pr.var  # optional alias for the contract variables

@pr.contract(
    pr.requires(v.x >= 0, v.y >= 0),  # clause calls (positional, first)
    pr.ensures(v.result >= v.x),
    pr.ensures(v.result >= v.y),
    ensures=v.result <= v.x + v.y,    # kwargs: one clause (or a tuple)
)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
```

- `requires` / `ensures` are AST-interpreted logical expressions, never
  evaluated. `and`/`or`/`not` are logical connectives (`×`/`⊎`/`¬`), not
  Python truthiness; `True`/`False` fold away.
- Variables live under `pr.var`: `pr.var.x` is a parameter, `pr.var.result`
  the return value. `v = pr.var` at module level (before the `def`) gives a
  shorter alias. `pr.old(e)` is the pre-state (identical to `e` here:
  parameters are immutable), `pr.all(...)` / `pr.any(...)` are n-ary
  conjunction/disjunction.
- Multiple clauses: kwargs take one clause (or a tuple of them);
  positional `pr.requires(e1, e2, ...)` / `pr.ensures(e1, e2, ...)` calls
  each contribute clauses. Requires clauses become separate hypotheses;
  ensures clauses conjoin.
- Supported types: `int` (AnTT `ℤ`), `bool`, and `float` — the latter maps
  to `RattleIeee.Float`, a vendored IEEE-754 binary64 model, so float
  semantics are exact (`0.1 + 0.2 != 0.3` verifies). See
  [docs/subset.md](docs/subset.md) for the float deltas (`/` by zero gives
  `inf`/`nan` instead of raising; `**`/`//`/`%` on floats rejected).
  Everything else is rejected with a source location.

## What is verified

Each function gets a `*_spec` declaration in the generated AnTT:
`(params) → [requires →]* ensures`, proved under `unfolding` by
`first_of (omega (linear[, division]), grind (linear[, division]))`.
`omega` handles linear integer arithmetic; `grind` adds the case splits
needed for `if`/`cond` bodies and `Bool` tests. Goals beyond that are
rejected — or discharged by hand through `?` holes (see Manual proofs).

## Limitations

- Only pure functions: assignments, `return`, `if`/`elif`/`else`,
  `pass`. No loops, calls, recursion, mutation, attributes, or dataclasses.
- `int` maps to AnTT `ℤ`. `//` and `%` use AnTT's Euclidean division:
  they match Python's floor semantics for a **positive** divisor; for a
  negative divisor the remainder sign differs, and division by zero
  yields `0` rather than raising.
- `**` requires a non-negative integer **literal** exponent (AnTT's `^`
  takes a `ℕ`); variable exponents are rejected. Constant bases fold.
- Contracts cannot call other functions; `pr.*` is limited to `var`,
  `old`, `all`, `any` and the decorator-only `requires`/`ensures`.
- Proof power is bounded by `omega`/`grind` over `native.Int`: linear
  arithmetic, `cond` case splits and `Bool` coercions. Nonlinear goals
  (e.g. `x*x` bounds) are typically rejected.
