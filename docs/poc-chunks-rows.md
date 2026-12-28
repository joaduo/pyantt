# PoC — `chunks.number_rows` in verified Python

Port of the pure computational core of Rattle's `examples/chunks`:
`number_rows` sets every pixel to its row number —

```
result[i] == i // width   for 0 ≤ i < len(pixels)
```

This is the smallest example of an **index-dependent list transform**:
each output element depends on its position. The plan asked for the
best achievable verification state; this file records what was tried,
what verifies, and the one goal that still needs a hand proof.

## Verdict

`uv run pyantt check poc/chunks_rows.py` → **rejected**, 10 of 12
generated declarations admitted. The whole spec library
(`poc/specs`, 17/17) verifies; of the generated decls, everything
admits except `number_rows_loop_spec` (its `suc` clause) and the
`number_rows_spec` that depends on it. Applying the one hand proof
below to the emitted project gives **12/12 — a fully verified build**.

## Encoding attempts

| Attempt | Outcome |
|---|---|
| `for i in range(len(pixels)): out.append(i // width)` | **Frontend-rejected**: `range`-for does not permit list accumulators (`loops.py` invariant synthesis covers affine scalars only). |
| `for x in pixels` carrying `(i, out)` or reading `len(out)` in the delta | **Frontend-rejected**: spine analysis can't couple the accumulator to a counter/index; the element function can't be index-dependent. |
| List comprehension `[i // width for i in range(len(pixels))]` | Same wall — comprehensions desugar to `for`+`append` under the same engines. |
| Recursive helper `decreases=len(pixels)-i` with the invariant in `requires` | Parses, but the generated `_rec_spec` fails for the same reason as `while` (below). |
| `while i < len(pixels)` + opaque external invariant + registered lemmas | **Best state** — the shipped `poc/chunks_rows.py`. 10/12 decls; only the `suc` clause fails. |

## The shipped design

`poc/chunks_rows.py` uses a `while` loop whose invariant is the
external prop `specs/src/rows.antt#rows_inv`:

```
rows_inv i out pixels w ≡  i ≤ len pixels  ∧  len out ≡ i  ∧  rows_invE i out w
rows_invE i out w       ≡  ∀j<i. out[j] ≡ j/w
```

Six facts are hand-proved in the lib and registered as always-on
tactic entries via `@pa.lemma(proof=…)`:

- `rows_start` / `rows_startE` — base case (`(0, [])`).
- `rows_step` / `rows_stepE` — `rows_inv i out` and `i < len pixels`
  give `rows_inv (i+1) (out ++ [i/w])`; the `E` variant is the
  pointwise `j < i ⊎ j ≡ i` split via `get_or-append{,_right}`.
- `rows_done` / `rows_doneE` — at `len pixels ≤ i` the invariant
  implies the postcondition (`len result ≡ len pixels` plus the
  element property).

With those entries the generated cascade proves the loop's `zero`
clause, the preservation (`_pres`) and decrease (`_dec`) lemmas, and —
once `_loop_spec` exists — the function spec `number_rows_spec` itself.

## The one hole: the `suc` clause

The fuel-indexed `number_rows_loop` unfolds to a `cond (ltb i len)`
guard. The generated `suc`-clause proof is the generic cascade

```
first_of (omega (linear, <registered lemmas>, lengths,
                 one_part …, _dec, _pres, IH),
          grind (same entries))
```

Both tactics fail:

- `omega` won't read entries whose types are headed by a named prop
  (`_dec`'s `rows_inv i out … → …` premise), and in any case can't
  case-split `cond`.
- `grind` doesn't split the `cond` into `ltb ≡ true` / `ltb ≡ false`
  hypotheses, so `i < len pixels` is never derivable; it instantiates
  its entries unboundedly and hits the 4M-step limit (12.8M still
  fails — divergence, not budget).

The closing proof is ~20 lines — `elim` the decision, `subst` the
`ltb` equation along a `(λ s. I s × bound s)` motive to reduce the
`cond`, then feed `_pres` + the induction hypothesis on the `yes`
branch and `omega` on the `no` branch. Exact patch (emitted
`src/chunks_rows.antt`):

```diff
-from native.Int use division, linear, ltb, of_nat, one_part, up
+from native.Int use dec_lt, division, linear, ltb, ltb-eq-false_iff,
+                    ltb-eq-true_iff, of_nat, one_part, up
-from std.Path use ◌≡◌
+from std.Path use subst, sym, ◌≡◌
```

```antt
number_rows_loop_spec (suc k) pixels width i out =
    λ hk hI.
    let tail : List ℤ = i / width ∷ [] in
    elim (dec_lt i (of_nat (length pixels))) [
    | yes hc ↦
        let step : up (of_nat (length pixels) - (i + 𝟙)) ≤ₙ k =
            omega (linear, hk, hI.0, hc,
                one_part (of_nat (length pixels) - i),
                one_part (of_nat (length pixels) - (i + 𝟙))) in
        subst (λ b. (λ (s : ℤ × List ℤ).
            (rows_inv s.0 s.1 pixels width)
            × (of_nat (length pixels) ≤ s.0))
          (cond b (number_rows_loop k pixels width (i + 𝟙) (out ++ tail)) (i, out))) (sym ((ltb-eq-true_iff i (of_nat (length pixels))).1 hc))
          (number_rows_loop_spec k pixels width (i + 𝟙) (out ++ tail) step
            (number_rows_loop_pres pixels width i out hI hc))
    | no hn ↦
        subst (λ b. (λ (s : ℤ × List ℤ).
            (rows_inv s.0 s.1 pixels width)
            × (of_nat (length pixels) ≤ s.0))
          (cond b (number_rows_loop k pixels width (i + 𝟙) (out ++ tail)) (i, out)))
          (sym ((ltb-eq-false_iff i (of_nat (length pixels))).1 (omega (linear, hn))))
          (hI, omega (linear, hn))
    ]
```

(The `let`-bound `tail` and the `(λ s. body) (cond …)` trick are
parse workarounds — a `[e]` literal collides with `elim`'s bracket.)

**Why the cascade can't express it**: generated spec proofs are
`first_of(…)` over *tactic calls and named lemma entries* only —
there is no slot for `elim`/`subst`/`let`-term proofs.
`@pa.contract(tactics=…)` replaces the argument list of `first_of`,
not its shape, so it can't inject the term either. A backend hook
that emits `elim (dec_lt c)` + `subst` skeletons for cond-guarded
loop-spec clauses would close this class of hole generically.

## Lessons for the subset/toolchain

- **Index-dependent transforms need `while` + explicit invariant.**
  Both `for` engines are structurally incapable — this is a real
  surface gap, not just a missing lemma.
- **Registered lemmas must have literal Π-types.** `omega`/`grind`
  don't look through entries headed by named props; lemma bodies
  referenced via `pa.antt` should return `≡`/`≤`/`record`-headed
  propositions (hence the `rows_*_p` statement abbrevs — the contract
  grammar has no `→`).
- **Keep `∀` out of readable positions.** The pointwise field
  `rows_invE` is `unfoldable` but *never named* on a generated
  `unfolding` line and never referenced in a contract position, so
  the cascade treats it as an atom produced only by registered
  lemmas. Every `∀`-headed obligation goes through a `*_p` lemma.
  (Wrapping it in `record`/`data` for stronger opacity didn't help:
  `record` changed nothing — the `suc` failure is the cond-split,
  not `∀` exposure — and `data` *regressed* `_pres`, since `grind`
  case-splits `data` and re-exposes the `∀`. `pa.antt` can't point at
  `record`/`data` anyway: `unfolding` only names definitions.)
- **`abbrevs` self-unfold everywhere.** Naming one on `unfolding` is a
  no-op; `unfoldable` is a convention, not enforced — it only enables
  `unfolding`/`omega` use when named.
- **Reduced check**: `rows_inv (i+1) (out++[i/w])` *alone* closes by
  cascade from `rows_inv i out` + `i < len` — the registered entries
  suffice. The failure is genuinely and only the `cond` case-split.
- **Workflow**: `uv run pyantt emit poc/chunks_rows.py -o /tmp/p` then
  `antt check /tmp/p/src/chunks_rows.antt` iterates ~1 s (bundled
  antt; the `poc/specs/lib` symlink mounts `std`/`native`).

## Reproducing

```sh
ln -s ~/.local/share/pyantt/lib poc/specs/lib   # machine-local mount (gitignored)
uv run pyantt check poc/chunks_rows.py          # rejected: _loop_spec suc + dependent
uv run pyantt emit poc/chunks_rows.py -o /tmp/poc-rows
# apply the suc-clause patch above to /tmp/poc-rows/src/chunks_rows.antt
~/.local/share/pyantt/bin/antt check /tmp/poc-rows   # 12/12 admitted
```
