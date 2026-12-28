# PyAnTT

A small, statically analyzed subset of Python whose function contracts are
translated into proof obligations and checked by
[AnTT](https://github.com/anthropics/rattle/tree/main/antt), the dependent
type theory / proof assistant from Anthropic's Rattle project.

PyAnTT is an independent frontend: it parses Python with `ast`, never
imports or executes the analyzed module, and generates `.antt` files that
AnTT checks.

**Note**: this is a proof-of-concept prototype with heavy usage of AI generated code.
Contributions and ideas are welcomed!

## Status

Research preview. PyAnTT checks a Python subset end-to-end: contracts,
calls between contracted functions, bounded `for`/`while` loops,
recursion, tuples/`Optional`/records/lists, exact floats and rationals,
and multi-module packages.

[docs/subset.md](docs/subset.md) is the reference for the accepted
surface and its semantic deltas;
[docs/rattle-comparison.md](docs/rattle-comparison.md) compares the
subset feature-by-feature with Rattle;
[docs/architecture.md](docs/architecture.md) documents the AnTT
integration.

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
uv run pyantt check examples/pkg                    # a whole package
uv run pyantt emit examples/increment.py -o /tmp/out   # just generate .antt
uv run pyantt show examples/increment.py            # dump the IR
```

`check` exits 0 when every contract is proved, 1 when AnTT rejects an
obligation, 2 on usage/parse errors. `--keep` preserves the temporary AnTT
project for inspection; `-o/--output` writes it to a directory (which is
cleaned of stale `.antt` files first). `check` also forwards
`--allow-holes`, `--goals`, `--step-limit N` and `-j N` to `antt check`.
`check`/`emit` print `warning:` lines for constructs whose verified
semantics diverge from Python's (Euclidean `//`/`%`, total `/`,
`raise → none`, `str`/`bytes`/bounded-int annotations); warnings never
fail the check unless `--warnings-as-errors` is passed.

### Manual proofs

When a true contract is beyond the automated tactics, the emitted `.antt`
files can be finished by hand — the Rattle open-goal workflow:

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
import pyantt as pa

v = pa.var  # optional alias for the contract variables

@pa.contract(
    pa.requires(v.x >= 0, v.y >= 0),  # clause calls (positional, first)
    pa.ensures(v.result >= v.x),
    pa.ensures(v.result >= v.y),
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
- Variables live under `pa.var`: `pa.var.x` is a parameter, `pa.var.result`
  the return value. `v = pa.var` at module level (before the `def`) gives a
  shorter alias. `pa.old(e)` is the pre-state (identical to `e` here:
  parameters are immutable), `pa.all(...)` / `pa.any(...)` are n-ary
  conjunction/disjunction.
- Multiple clauses: kwargs take one clause (or a tuple of them);
  positional `pa.requires(e1, e2, ...)` / `pa.ensures(e1, e2, ...)` calls
  each contribute clauses. Requires clauses become separate hypotheses;
  ensures clauses conjoin.
- Supported types: `int` (AnTT `ℤ`), `bool`, `float` (exact IEEE-754
  binary64 via the vendored `RattleIeee` model — `0.1 + 0.2 != 0.3`
  verifies), `fractions.Fraction` (exact `ℚ`), `str`/`bytes`
  (`List ℤ` of code points), `tuple[…]`, `Optional[T]`/`T | None`,
  `list[T]`, `NamedTuple` classes and `@dataclass(frozen=True)` records,
  and `class X(int)` wrappers carrying `__pa_bounds__` for fixed-range
  ints. See [docs/subset.md](docs/subset.md) §1 for the full surface —
  bodies, contracts, loops, calls, records — and its semantic deltas.
- Bodies may call other `@pa.contract` functions in the checked package
  (a directory argument checks a whole package; imports between its
  modules resolve like Python's). Self-recursion and mutual recursion
  verify with a `decreases=` measure; `for i in range(…)` /
  `for x in xs` loops verify without user invariants in the recognized
  accumulator shapes, and `while` loops take user-written
  `invariants=`/`measure=` annotations. `@pa.spec`/`@pa.lemma` name and
  prove reusable contract propositions; `pa.antt(path, decl)` embeds a
  hand-written AnTT declaration.

## What is verified

Each contract-annotated function gets a `*_spec` declaration in the
generated AnTT: `(params) → [requires →]* ensures`. Most proofs are
discharged by the generated cascade
`first_of (omega (linear[, division]), grind (linear[, division]))`;
conjuncts with nonlinear integer arithmetic are sent to the bundled AnTT
`solver` library (`ring`/`nlinarith`); goals beyond that are rejected —
or discharged by hand through `?` holes (see Manual proofs).

## Limitations

- Pure functions only: assignments, `return`, `if`/`elif`/`else`,
  bounded `for`/`while` loops, calls to other contract functions in the
  checked package, and recursion with a scalar `decreases=` measure. No
  mutation of shared state, I/O, `try`/`with`, or dynamic features.
- `int` maps to unbounded `ℤ`. `//` and `%` use AnTT's Euclidean
  division: they match Python's floor semantics for a **positive**
  divisor; for a negative divisor the remainder sign differs, and
  division by zero yields `0` rather than raising.
- `**` requires a non-negative integer **literal** exponent (AnTT's `^`
  takes a `ℕ`); variable exponents are rejected. Constant bases fold.
- `float` is exact IEEE-754: `**`/`//`/`%` on floats and `Fraction`/`float`
  mixing are rejected, and `Fraction`'s `/` is total (`x / 0` computes a
  junk value instead of raising).
- `-> T | None` implicitly wraps bare `T` returns in `some`; bare
  `x = None` with no annotation is rejected.
- Proof power is bounded by `omega`/`grind` plus the nonlinear solver
  channel; goals beyond that go through the manual channel. The full
  rejection list and semantic deltas are in
  [docs/subset.md](docs/subset.md) §1 and §3.
