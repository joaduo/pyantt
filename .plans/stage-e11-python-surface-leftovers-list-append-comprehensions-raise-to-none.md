<!-- project: pyantt -->

# Stage E11 — Python surface leftovers: list append, comprehensions, raise to none

# Stage E11 — Python surface leftovers: list `append`, comprehensions, `raise`→`none`

**Status: done.** All three surfaces landed and verify end-to-end:

- `xs.append(e)` — statement sugar for `xs = xs + [e]`; inside `for x
  in xs` bodies it produces `++` deltas (the `[x]`-singleton case uses
  the no-shadow `a ++ xs` spec), and `if`-guarded appends produce
  `ite`-concatenated deltas.
- `[f(x) for x in xs (if …)*]` desugars to a generated `_comp`
  accumulator + `for` + `append`; set/dict comps, `range(…)` sources,
  and multi-`for` are rejected.
- `raise` in a `T | None` return lowers to `none`; rejected elsewhere.

Latent fix in `backend.py`: `E_length`/`E_nonneg` shadow-lemma proofs
emit `omega (linear, …)` but `linear` was only `use`d when an int acc
existed — list-only accumulator loops (all-append) failed scope-check.
`use("linear")` now fires whenever a shadow prop decl is emitted.

## Context

Three small decided items bundled (§16A, §9B-A):

1. **List `append`/`push` surface** — prerequisite for comprehensions;
   lists currently support concat `++` only.
2. **Comprehensions → `for` desugar** — `[f(x) for x in xs]` lowers to
   a generated loop + append.
3. **`raise` → `none` for `Optional` returns** — `-> T | None` +
   `raise X` lowers to `none`; partiality clauses stay out.

## Syntax

```python
def evens(xs: list[int]) -> list[int]:
    return [x * 2 for x in xs]          # comprehension → loop+append

def parse(s: str) -> int | None:
    if bad(s):
        raise ValueError                # → none
    return n
```

`append` may also appear directly in bodies:

```python
acc = []
for x in xs:
    acc.append(f(x))
```

## Implementation notes

- `body.py`: recognize `list.append(x)` method calls on list-typed
  targets and `xs.append` inside `for x in xs` loops (the existing
  list-loop machinery must learn the append accumulator shape —
  extend `analyze_list_for` accumulator classification: `++` exists,
  add single-element append → `xs ++ [x]` or native `snoc` if the lib
  has it — check `native.List` lemmas for the cheapest encoding).
- Comprehensions: desugar in `body.py` before loop analysis —
  `[expr for x in xs]` → generated accumulator + `for x in xs` +
  append; support `if` filters only if trivial, else reject clearly.
  Dict/set comprehensions: reject (out of scope).
- `raise`: in `body.py`, `raise <anything>` inside a function whose
  return ty is `Option` lowers to `none` (the raised value is
  discarded — document this); `raise` in non-Optional returns and
  `try`/`except` stay rejected. `return` after raise is unreachable —
  normal SSA merge handles it.
- Contracts unchanged: `-> T | None` already means `Option T`.

## Tests

- Unit: append IR, comprehension desugar shape, raise→none lowering,
  rejections (dict/set comps, raise in non-Optional).
- E2E: comprehension over ints verifying a length/spec property;
  parse-style function returning `none` on the raise path.
- Example under `examples/`.

## Verification

`uv run pytest tests/ -q` green.

