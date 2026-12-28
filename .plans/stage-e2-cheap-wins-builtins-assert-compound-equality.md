<!-- project: pyantt -->

**Status: done** — all three items implemented, unit + e2e tests green
(251 passed), `examples/builtins_assert_eq.py` verifies. §10B guarded
bitwise skipped per plan.

# Stage E2 — cheap wins: builtins, assert, compound equality

# Stage E2 — cheap expressiveness wins: builtins, `assert`, compound `==`

## Context

Three small, independent expressiveness gaps from
`expressiveness-gaps.md` §9/§10/§13 (proposals doc §9, §10, §13,
§16A). Bundle them in one stage — each is cheap and they compose.

## Items

### 1. Builtins `abs` / `min` / `max` (§10A)

- Body lowering (`body.py`): `abs(x)`, `min(a, b)`, `max(a, b)` map
  to AnTT `abs` / `ite (le a b) a b` (or `native.Int` lemmas if the
  bundled lib exposes them — check `~/.local/share/pyantt/lib/native`).
- Contract AST (`contracts.py`): `pa.abs(e)`, `pa.min(a, b)`,
  `pa.max(a, b)` PROP/value nodes so specs can mention them.
- Guarded bitwise (§10B, optional if trivial): `& | ^ << >>` on ints
  lower to `native.Bits`-style ops **only** under
  `requires x >= 0 and y >= 0`; otherwise keep rejecting. Skip if it
  complicates the stage — can be split out.

### 2. `assert` → generated `requires` (§9A/§16A)

- `assert cond` in a body becomes an internal proof obligation: the
  generated spec must show `cond` holds (discharged against the
  function's `requires` + path conditions). Python-faithful: assert
  is a runtime check; here it is a proof obligation.
- Implementation: `body.py` emits an `assert` IR node (or reuses an
  existing assume/obligation mechanism if one exists); `backend.py`
  emits it as an extra subgoal in the spec's proof script, before
  the ensures goal. `assert cond, msg` — ignore/reject the message
  arg (or allow and ignore).
- `assert` at module level or outside functions: reject.

### 3. Compound `==` deciders (§13A)

- Bodies currently reject `==`/`!=` between tuple/Option/list values
  (no Bool decider). Generate a structural decider per compound
  type: tuples → `and` of component `==`; `Option` → `isnone` checks;
  lists → defer (needs element decider + length; skip lists unless
  trivial).
- Contracts keep `==` as `≡` — unchanged.

## Tests

- Unit tests per item in `test_frontend.py` (IR shapes, rejections).
- E2E in `test_e2e.py` only where a real `antt` verdict is needed
  (e.g. an assert that should fail verification).
- New `examples/` file exercising abs/min/max + assert + tuple `==`.

## Verification

`uv run pytest tests/ -q` green; `uv run pyantt check` on the new
example.

