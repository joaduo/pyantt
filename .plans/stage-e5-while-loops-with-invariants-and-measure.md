<!-- project: pyantt -->

# Stage E5 — while loops with invariants and measure

# Stage E5 — `while` loops with user invariants and measure

## Status: done

Landed surface **3A only** — `invariants={label: prop}` plus
`measure=<int expr>` / `measure={label: expr}`, all AST forms (the
string `measure=` shown in the sketch is not implemented; a bare
expression is canonical for a single loop). 3C (external `.antt`
invariant files via `proofs=`) remains the noted follow-up. Known
boundary: invariants the `omega`/`grind` cascade can't prove —
nonlinear shapes like `2s ≡ i(i−1)` — refuse at `<f>_<label>_pres`;
the manual channel (`--holes`, `@pa.lemma`) is the fallback.

## Context

`while` is rejected outright; only two narrow `for` shapes get
auto-synthesized invariants. Real iterative code (search, descent,
state machines, parsing) needs user-written invariants + a
termination measure — Rattle's `proofs/Invariants.antt` loop-record
model.

Prerequisites: Stage E1 (`pa.antt`) for external invariant/proof
files; Stage E3 (`@pa.spec`/`@pa.lemma`) recommended before this —
invariants are exactly the kind of named spec E3 provides, and hard
while-proofs need lemmas. If E3 hasn't landed, invariants can still
be inline contract AST.

Design source: `expressiveness-proposals.md` §3; `expressiveness-gaps.md` §3.

## Chosen surfaces (3A + 3C)

### 3A — decorator kwargs

```python
@pa.contract(
    requires=pa.var.n >= 0,
    ensures=pa.var.result == pa.var.n * pa.var.n,
    invariants={
        "outer": pa.all(
            pa.var.i >= 0 and pa.var.i <= pa.var.n,
            pa.var.acc == pa.var.i * pa.var.i),
    },
    measure="n - i",
)
def f(n: int) -> int:
    i = 0
    acc = 0
    while i < n:
        acc += i * i
        i += 1
    return acc
```

- `invariants` maps loop labels → contract-AST propositions over
  pre-state vars + loop vars. `measure` is a contract expression
  (never a raw string eval'd — parse it through the contract
  grammar; the example shows a string for readability but the AST
  form `measure=pa.var.n - pa.var.i` is preferred — decide and
  document one canonical form).
- Loop vars must be declared/inferrable: the frontend needs types
  for `i`, `acc` — extend signature/body analysis to collect
  while-loop variables (assignments before the loop + in body).

### 3C — external `.antt` invariants

```python
@pa.contract(..., proofs="proofs/f.invariants.antt")
```

The decorator names a hand-written AnTT file containing the loop
record; the backend mounts it (Stage E1 machinery) and the generated
spec references its fields — literally Rattle's `proofs/` split.
Include this if E1's mount plumbing generalizes cheaply; otherwise
land 3A first and note 3C as follow-up.

## Implementation notes

- IR: new `While` node (or extend loop IR) carrying condition,
  body, invariant refs, measure expr. `body.py` currently rejects
  `while` — replace rejection with compilation when annotations are
  present; keep rejecting unannotated `while`.
- Termination: emit fuel recursion on the measure like the `for`
  helpers do (native-ℕ fuel, `up m`), with a decrease obligation per
  back-edge. Reuse `loops.py`/backend fuel machinery where possible.
- Invariant obligations: entry (invariant holds before first
  iteration), preservation (body + cond ⇒ invariant after), exit
  (¬cond ∧ invariant ⇒ ensures). These become spec subgoals —
  likely `?`-hole/manual-channel-compatible from the start.
- Scope limit for v1: single non-nested `while` per function, or
  labeled loops via the `invariants` dict keys; nested whiles can
  come later.

## Tests

- Unit: annotated `while` lowers to While IR; unannotated still
  rejected; missing invariant for a loop → clear error.
- E2E: the sum-of-squares example above (or simpler countdown) must
  verify; one with a wrong invariant must fail.

## Verification

`uv run pytest tests/ -q` green; example under `examples/`.

