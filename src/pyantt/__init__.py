"""PyAnTT: a small, statically analyzed subset of Python verified through AnTT.

The ``contract`` decorator and the ``pa`` namespace exist so that annotated
modules remain importable Python. PyAnTT itself never executes the analyzed
module: contracts are read from the AST, and ``pa.var.x > 0 and ...`` is
interpreted as a logical formula, not evaluated.
"""

from __future__ import annotations

__all__ = ["contract", "pa", "var", "requires", "ensures", "antt", "spec", "lemma", "tactics", "unfolds"]
__version__ = "0.2.0"


class _Symbol:
    """A placeholder for contract expressions evaluated at runtime.

    ``pa.var.amount > 0 and pa.var.account.balance >= pa.var.amount`` must not crash when
    Python evaluates decorator arguments at import time. Every operation on a
    ``_Symbol`` yields another ``_Symbol``; ``bool`` of one is ``True`` so
    ``and``/``or``/``not`` work.
    """

    __slots__ = ("_name",)

    def __init__(self, name: str = "pa") -> None:
        self._name = name

    def __getattr__(self, item: str) -> "_Symbol":
        if item.startswith("__") and item.endswith("__"):
            raise AttributeError(item)
        return _Symbol(f"{self._name}.{item}")

    def __call__(self, *args: object, **kwargs: object) -> "_Symbol":
        return _Symbol(f"{self._name}(...)")

    def __bool__(self) -> bool:
        return True

    def _op(self, _other: object) -> "_Symbol":
        return _Symbol(self._name)

    __add__ = __radd__ = __sub__ = __rsub__ = _op
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = _op
    __floordiv__ = __rfloordiv__ = __mod__ = __rmod__ = _op
    __pow__ = __rpow__ = _op
    __lt__ = __le__ = __gt__ = __ge__ = __eq__ = __ne__ = _op
    __and__ = __rand__ = __or__ = __ror__ = __xor__ = __invert__ = _op
    __neg__ = __pos__ = _op
    __getitem__ = _op

    def __iter__(self):
        # `all(... for i in pa.range(...))` evaluates at import: iterating
        # a symbol yields nothing, so `all`/`any` see an empty domain.
        return iter(())


class _PaModule:
    """The ``pa`` namespace: attribute access yields contract symbols."""

    def __getattr__(self, item: str) -> _Symbol:
        return _Symbol(f"pa.{item}")


def contract(*args: object, **kwargs: object):
    """Decorator marking a function with a PyAnTT contract.

    At runtime this is a no-op that returns the function unchanged; the real
    work happens statically in the PyAnTT checker, which reads the decorator
    arguments from the AST and never calls this function.
    """
    if len(args) == 1 and callable(args[0]) and not kwargs:
        return args[0]

    def decorator(func):
        return func

    return decorator


def spec(func=None, **_kwargs):
    """Decorator marking a reusable contract proposition (`@pa.spec`).

    At runtime this is a no-op; the checker reads the function's `return`
    expression from the AST and emits it as a named `abbrev pub`
    proposition, callable from contracts and other specs.
    """
    if callable(func):
        return func

    def decorator(f):
        return f

    return decorator


def lemma(func=None, **_kwargs):
    """Decorator marking a `@pa.lemma` — a `@pa.spec` whose statement is
    also proven and registered as a tactic entry in the module's
    generated proofs. `proof="file.antt#decl"` names an existing external
    declaration instead of generating a proof."""
    if callable(func):
        return func

    def decorator(f):
        return f

    return decorator


def tactics(*args: object, **_kwargs) -> _Symbol:
    """`pa.tactics("omega (linear), grind (linear, my_lemma)")` — the
    `first_of` argument list used instead of the default cascade for a
    `@pa.contract(tactics=…)` spec proof; `pa.tactics(term="…")` emits
    the whole proof expression verbatim instead (`first_of` admits
    tactic calls only, so raw proof terms need `term=`)."""
    return _Symbol("pa.tactics(...)")


def unfolds(*args: object, **_kwargs) -> _Symbol:
    """`pa.unfolds("native.Rat.computes", "my_lemma")` — declaration
    names appended to the `@pa.contract(unfolds=…)` spec's `unfolding`
    line (dotted `lib.mod.decl` names resolve through the project
    mounts)."""
    return _Symbol("pa.unfolds(...)")


pa = _PaModule()
pa.contract = contract  # type: ignore[attr-defined]
pa.spec = spec  # type: ignore[attr-defined]
pa.lemma = lemma  # type: ignore[attr-defined]
pa.tactics = tactics  # type: ignore[attr-defined]
pa.unfolds = unfolds  # type: ignore[attr-defined]

# `pa.var.<name>` / `v = pa.var` aliases and the `pa.requires(...)` /
# `pa.ensures(...)` clause constructors must evaluate when the decorated
# module is imported; the static checker reads them from the AST instead.
var = _Symbol("pa.var")
requires = _Symbol("pa.requires")
ensures = _Symbol("pa.ensures")
# `pa.antt(path, decl)` returns a callable placeholder so that
# `pa.antt(path, decl)(contract args...)` (also with `as_="alias"`)
# evaluates without crashing at import; the checker reads the reference
# from the AST.
antt = _Symbol("pa.antt")
