# PyRattle

A small, statically analyzed subset of Python whose function contracts are
translated into proof obligations and checked by
[AnTT](https://github.com/anthropics/rattle/tree/main/antt), the dependent
type theory / proof assistant from Anthropic's Rattle project.

PyRattle is an independent frontend: it parses Python with `ast`, never
imports or executes the analyzed module, and generates `.antt` files that
AnTT checks.

## Status

Research preview. See [`.plans/pyrattle.md`](.plans/pyrattle.md) for the plan
and [`.plans/architecture.md`](.plans/architecture.md) for the research
findings.

## Requirements

- Python >= 3.10, [uv](https://docs.astral.sh/uv/)
- AnTT: either your own checkout of
  [anthropics/rattle](https://github.com/anthropics/rattle) (`antt/` with
  `lib/` and a built `target/release/antt`), or the copy bundled at
  `~/.local/share/pyrattle/` (`lib/` + `bin/antt`). Point PyRattle at your
  own checkout with `ANTT_HOME` / `ANTT_BIN` (or `--antt-home` /
  `--antt-bin`); without them the bundled copy is used.

## Usage

```sh
uv sync
uv run pyrattle check examples/increment.py
uv run pyrattle emit examples/increment.py -o /tmp/out   # just generate .antt
uv run pyrattle check examples/ -o build/pyrattle        # a whole directory
```

`check` exits 0 when every contract is proved, 1 when AnTT rejects an
obligation, 2 on usage/parse errors. `--keep` preserves the temporary AnTT
project for inspection; `-o/--output` writes it to a directory (which is
cleaned of stale `.antt` files first).

## Syntax

```python
import pyrattle as pr

@pr.contract(
    requires=pr.x >= 0 and pr.y >= 0,
    ensures=pr.result >= pr.x and pr.result >= pr.y,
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
- `pr.<param>` refers to a parameter, `pr.result` to the return value,
  `pr.old(e)` to its pre-state (identical to `e` here: parameters are
  immutable), `pr.all(...)` / `pr.any(...)` to n-ary conjunction/disjunction.
- Supported types: `int` (AnTT `ℤ`) and `bool`. Everything else is rejected
  with a source location.

## What is verified

Each function gets a `*_spec` declaration in the generated AnTT:
`(params) → [requires →] ensures`, proved under `unfolding` by
`first_of (omega (linear[, division]), grind (linear[, division]))`.
`omega` handles linear integer arithmetic; `grind` adds the case splits
needed for `if`/`cond` bodies and `Bool` tests. Goals beyond that are
rejected loudly — there are no proof holes.

## Limitations

- Only pure functions: assignments, `return`, `if`/`elif`/`else`,
  `pass`. No loops, calls, recursion, mutation, attributes, or dataclasses.
- `int` maps to AnTT `ℤ`. `//` and `%` use AnTT's Euclidean division:
  they match Python's floor semantics for a **positive** divisor; for a
  negative divisor the remainder sign differs, and division by zero
  yields `0` rather than raising.
- `**` requires a non-negative integer **literal** exponent (AnTT's `^`
  takes a `ℕ`); variable exponents are rejected. Constant bases fold.
- Contracts cannot call other functions; `pr.*` mentions only parameters,
  `result`, `old`, `all`, `any`.
- Proof power is bounded by `omega`/`grind` over `native.Int`: linear
  arithmetic, `cond` case splits and `Bool` coercions. Nonlinear goals
  (e.g. `x*x` bounds) are typically rejected.
