<!-- project: pyantt -->

# Gap: rq facts under ite path conditions

# Gap: callee `rq` facts don't get path-condition feed under `ite`

## Context

Found by the auth PoC in `pyantt-programs` (`docs/poc-auth.md` — read
it first). When a `@pa.contract` call site sits inside an `if`/`ite`
arm, the generated caller spec emits the callee's instantiated
requires as plain lets — WITHOUT the path-condition implication that
`while` sites get (`P → …`). Result: facts like `not rec.locked` that
only hold on that branch can never be discharged, so conditional
callers fail verification even when the code is correct. The auth PoC
worked around it by restructuring; this is the real fix.

## Goal

Make call-site `rq` discharge receive the same path-condition feed
that loop sites already use, so branch-local facts reach the callee
requires proof.

## Steps

1. Reproduce minimally: a contract fn calling another contract fn
   inside `if cond:` where the callee's requires need `cond`-local
   facts. Confirm the emitted `.antt` lacks the implication let that
   `while` emits (compare `backend.py` emission for `call` vs
   `loopcall`/`while` sites — `_group_call_paths`/`_bool_prop` are the
   existing machinery for collecting `ite` path conditions).
2. Extend the `call`-site spec emission to collect path conditions
   the same way and emit `P → rq` (or the equivalent let shape the
   cascade can feed).
3. Verify the auth PoC's `issue_session`-in-conditional case closes
   without the workaround; remove/keep the workaround per result.
4. Regression: `uv run pytest tests/ -q` green; add a frontend/e2e
   test for conditional call requires.

## Notes

- Target repo: **pyantt**. The workaround documented in
  `pyantt-programs/docs/poc-auth.md` is the acceptance signal.
- Check whether the same gap affects `assert` obligations or other
  generated decls that consume path conditions.

## Status — completed 2026-12-29

- `_call_sites` → `_call_sites_with_paths` (`(cond, polarity)` pairs,
  same walk as `_group_call_paths`/`_loop_sites_with_paths`);
  `instantiated` tuples carry the site's `ite` path, and
  `instantiate_calls_in` seeds loop-Ψ/invariant-internal calls with the
  enclosing loop site's path.
- `_callee_lets` emits `let rq : P → requires` and `let en : P →
  ensures` under a non-empty path — the `while`-site implication shape:
  the `en` proof is a `first_of` composing `callee_spec args` with the
  `rq`s as tactic entries. Path-gated lets stay out of the ℚ ▸-feed
  pool, as `while` `en`s do.
- `assert`/`f_size` decls already telescope path props; worker clause
  proofs fire callee-spec entries under the goal's own case splits —
  `render_function`'s let-script was the only consumer missing the feed.
- Verified: minimal repro (`if x > 0: return twice_pos(x)`) was rejected
  before, admits now; the auth PoC's `issue_session` regained its
  "sessions only for unlocked users" gate (`unlocked: bool` — record
  types differ across encodings) and both compositions' `ok` branches
  discharge it (`sessions.antt`'s `rq3 : (login …).0 ≡ true → …`).
- Regression: `uv run pytest tests/ -q` green (673); new tests:
  `test_call_render_requires_lets_under_ite` (frontend) +
  `test_call_requires_discharged_under_{if,else}_branch` /
  `test_call_requires_under_if_branch_still_checked` (e2e).

