<!-- project: pyantt -->

# Stage E3 — spec libraries: pa.spec and pa.lemma

# Stage E3 — spec libraries: `@pa.spec` functions and `@pa.lemma`

## Context

Contracts today are inline AST only — no way to name and reuse a
spec ("the root of this quadratic") or register a lemma into the
tactic ruleset. Rattle does this with `abbrev`s in `specs/` and `pub`
lemmas in `proofs/`. This stage adds the Python-side expressive core.

Prerequisite already landed or landing: Stage E1 (`pa.antt`) covers
the external-file fallback (proposal options 1C/5C) — this stage adds
the in-Python surfaces (1A, 5A/5B).

Design source: `expressiveness-proposals.md` §1, §5, §6.

## Item 1 — `@pa.spec` functions (proposal §1A)

```python
@pa.spec
def root_spec(a: float, b: float, c: float):
    return pa.some(pa.formula(a, b, c)) == pa.var.result

@pa.contract(ensures=root_spec(pa.var.a, pa.var.b, pa.var.c))
def root(...): ...
```

- New decorator `pa.spec`: the function body is parsed with the
  **contract grammar** (AST-interpreted, never executed) and returns
  a proposition. Emitted as an AnTT `abbrev pub <name>` with binders
  for the parameters; callable from other contracts/specs.
- `pa.var.result` inside a spec refers to the *call-site* result —
  needs care: either specs take result as an explicit parameter
  (simpler, recommended) or support a `pa.var.result` placeholder
  substituted at the call site. Decide during implementation; prefer
  explicit parameter for v1.
- Name resolution: spec functions are module-level; cross-module
  spec calls wait for the cross-module stage — reject imports of
  specs for now with a clear error.

## Item 2 — `@pa.lemma` (proposal §5A/5B)

```python
@pa.lemma(name="mod_nonneg")
def _():
    return pa.var.b % abs(pa.var.b) >= 0
```

- Emits an `abbrev pub` (the lemma statement) and registers it into
  the ruleset imports of generated specs in the module — start with
  always-on for the module (simplest), add opt-out via
  `lemmas=False` kwarg only if trivial.
- Statement-only lemmas (no proof body in Python) — proofs come from
  `grind` unfolding or hand-written `.antt` via Stage E1. A
  `proof="file.antt#decl"` variant (5B) can be included if cheap:
  statement checked against the decl signature is hard; v1 may just
  document that the `.antt` decl must exist and match arity.
- Lemmas usable inside contracts: `ensures=... and mod_nonneg(pa.var.b)`
  — i.e., spec-application syntax shared with Item 1. Consider
  implementing both items on the same "named contract function"
  machinery: `@pa.spec` and `@pa.lemma` differ only in emission
  target (abbrev callable vs ruleset-registered lemma).

## Item 3 — tactic override (proposal §6A, cheap add-on)

`@pa.contract(..., tactics=pa.tactics("grind (linear, division, nl)"))`
emits a custom `first_of` argument list instead of the fixed cascade.
First verify which rulesets the bundled `antt`'s `grind` accepts —
if `nl` doesn't exist, still ship the override mechanism (users can
name `omega`, `grind` variants) and document the limitation.

## Tests

- Unit: spec/lemma decorators parse, emit correct IR, reject misuse
  (spec used in body position, lemma with non-prop body, etc.).
- E2E: a contract whose ensures needs a user lemma that `grind`
  can't close alone — the canonical payoff test.

## Verification

`uv run pytest tests/ -q` green; new example under `examples/`.


## Status — DONE

All three items landed, `uv run pytest tests/ -q` green (281 passed):

- **Item 1 `@pa.spec`**: `SpecDecl` IR + `abbrev pub <name> : … → Type 0`
  emission; contract-grammar `return <prop>` body (optional docstring);
  callable from contracts/specs as `name(args)` → `specref` node; spec
  dag (recursion rejected); `name=` rename; forward refs OK.
  `pa.var.result` in a spec is rejected — the checked value is an
  explicit parameter (v1 decision, as recommended). Cross-module spec
  applications rejected via the imported-names check.
- **Item 2 `@pa.lemma`**: abbrev + generated `pub <name>_proof` (default
  cascade), registered as always-on tactic entries in every generated
  proof of the module (spec proofs, callee `let` subgoals, loop/rec
  proofs). `proof="file.antt#decl"` mounts an external decl instead
  (Stage-E1 machinery) — verified end-to-end. A lemma sees only
  earlier lemmas in its own proof.
- **Item 3 `tactics=`**: `pa.tactics("…","…")` or a plain string —
  verbatim `first_of` args for that spec's proof; bundled-lib names
  auto-imported via `_MODULE_OF`; rejected on recursive functions.
  (`nl` indeed doesn't exist in bundled antt — documented.)
- Tests: ~25 unit cases in `test_frontend.py`; e2e payoff in
  `test_e2e.py` — `x⁴ ≥ 0` fails bare cascade, verifies with
  `sq_nonneg` lemma. Example: `examples/spec_library.py`. Docs:
  `docs/subset.md` §1 + §3.x, `AGENTS.md`.
