<!-- project: pyantt -->

# stage-a-if-without-else-return-drop

Status: completed

# Stage A — fix `if` without `else` dropping a returning branch

## Context

Parent plan: `expressiveness-stages-from-sorting-poc` (gap item 1).
PoC source: `pyantt-programs` `examples/advanced/sorting.py` /
`docs/poc-sorting.md` on branch
`personal/poc-verified-sorting-insertion-sort-and`.

In `body.py:_if`, an `if` with no `orelse` compiles the missing else as
`_Seq(env.copy(), None, False)`. When the `then` branch is noreturn and
the `if` is the last statement of its enclosing block, the continuation
term is `None`; `combine(ret_t, cont.term)` returns `None`, so the
enclosing branch looks like it falls through and the returned term —
including calls inside it — disappears from the emitted function.

Minimal repro (currently emits `ite(x>0, 3, 2)`; `return 1` is gone):

```python
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    if x > 0:
        if y > 0:
            return 1
    else:
        return 2
    return 3
```

Expected semantics: `ite(x>0, ite(y>0, 1, 3), 2)` or an equivalent
correct term. In the PoC this made the recursive
`partition_sort(lo) + eq + partition_sort(hi)` call vanish; the
workaround was a dead `return []` after the inner `if`.

## Goal

Make the frontend either compile this shape correctly by giving the
missing `else` the enclosing continuation, or reject it loudly with a
precise `PyanttError`. No silent term drop, no `AssertionError`, and no
emitted function missing calls.

## Proposed work

1. Reproduce with `parse_file` / `pyantt emit` on the snippet above and
   on the sorting PoC with the workaround removed; capture the current
   IR and `.antt` output.
2. Trace `_Seq` / `_if` continuation flow in `body.py` (`_seq`, `_if`,
   `_merge_envs`, `cont_path` polarity for `assert` and call/loop
   `let` facts). Decide between:
   - **Correct merge (preferred):** treat `if c: <noreturn>` without
     `else` as `ite c <then> <rest-of-enclosing-sequence>`. This likely
     needs continuation-passing or a pre-pass that makes the fallthrough
     continuation explicit. Preserve path-condition polarity for `assert`
     obligations and generated `rq`/`en` lets.
   - **Loud rejection (fallback):** if correct merge requires broad
     changes, reject the shape with an error naming the `if` location
     and explaining that a returning `if` without `else` must be
     followed by a return in the same block. Do not leave silent
     behavior.
3. Regression tests in `tests/test_frontend.py` (IR shape or error) and
   `tests/test_e2e.py` (verifies or rejects as chosen). Cover nested
   `if`s, `elif` chains, and interaction with `raise`/`Optional`.
4. Update `docs/subset.md` statement/expression rules and §3.3 if the
   accepted surface or semantics change.

## Constraints

- English-only artifacts.
- No public API breakage beyond rejecting a shape that was unsound.
- Keep `assert` path conditions and call/loop `let` facts correct under
  the new merge.
- Do not change `for`/`while` restrictions incidentally.

## Done when

- [x] The repro no longer drops `return 1`: either the IR contains both
  returns or `parse_file` raises a clear `PyanttError`.
- [x] `uv run pytest tests/test_frontend.py -q` and `uv run pytest tests/ -q`
  are green (e2e skips if `antt` is missing).
- [x] The sorting PoC still compiles; in a scratch copy with the workaround
  removed, the recursive call is present or the rejection is explicit.
