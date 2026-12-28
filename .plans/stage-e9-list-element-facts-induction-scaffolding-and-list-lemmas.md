<!-- project: pyantt -->

# Stage E9 — list element facts: induction scaffolding and list lemmas

# Stage E9 — list element facts: induction scaffolding + list lemmas

**Status: COMPLETE.** Both surfaces landed and verify end-to-end:
(A) every shadow `E_j` is emitted with a proved `E_j_fold` foldr
characterization and a proved conditional property lemma
(`E_j_nonneg` for int accs, `E_j_length` for list accs; `?`-skeletons
under `emit --holes`); (B) `@pa.lemma` with a `list` param gets
clause-style `name_proof` spine induction (IH entry in the step;
omitted for `forall` bodies). `uv run pytest tests/ -q` green
(422 passed); example `examples/list_element_facts.py` verifies 5
functions / 20 decls. Documented in `docs/subset.md` §2/§3.1 and
AGENTS.md conventions.

## Context

Decision (§12A+B, both): shadow functions `E` generated for
`for x in xs` loops are opaque — can't prove `E xs ≥ 0`,
`length (E xs) ≡ length xs`, or per-element properties. Two surfaces:

- **A (automatic):** when a shadow `E` is emitted, also emit its
  induction scaffolding — base/step clauses proved by the backend —
  leaving only *property* lemmas as holes.
- **B (user surface):** `@pa.lemma` over list recursion, enabled by
  E3 lemmas + E4 quantifiers (both landed).

`pa.antt` external inductions remain the fallback (C).

## Implementation notes

### A — generated scaffolding

- `backend.py`: for each `helper.shadows` entry, emit alongside `E`
  its spec skeleton: fold characterization (`E xs ≡ fold step a₀ xs`)
  proved by the existing spine-recursion clauses, plus named property
  decls (`E_nonneg`-style) emitted as `?` holes so `--allow-holes` /
  `--goals` / manual channel can fill them.
- Reuse the spine-recursion emission already used for `L` helpers —
  the induction is the same shape; only the property statements are
  new.
- Keep default `check` strict: holes still fail unless
  `--allow-holes`; the win is that the *structure* is proved, users
  only supply properties.

### B — `@pa.lemma` over lists

- Verify E3's `@pa.lemma` accepts list-typed params and recursion —
  if the lemma body can express spine recursion over `List`, document
  the pattern; if not, extend minimally (lemmas may need the same
  fuel/recursion encoding as contracted functions — assess and pick
  the cheapest correct path).
- Canonical example to support:

```python
@pa.lemma
def sum_nonneg(xs: list[int]):
    # ∀ x ∈ xs, x ≥ 0  →  result ≥ 0   (uses E4 quantifiers)
```

- List lemmas join the module ruleset like E3 lemmas; `pa.antt`
  remains for hand inductions.

## Tests

- Unit: shadow emission now includes spec skeleton decls.
- E2E: a `for x in xs` accumulator where a property lemma
  (`E xs ≥ 0`) is discharged — via generated hole + manual fill, and
  via a `@pa.lemma` if B lands.

## Verification

`uv run pytest tests/ -q` green; example under `examples/`.

