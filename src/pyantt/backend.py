"""AnTT backend: render verification IR to `.antt` files and an
`antt-project.json`, producing a checkable AnTT library.

Layout written under the output directory::

    antt-project.json
    src/Lib.antt        -- `pub mod <module>` per Python file
    src/<module>.antt   -- definitions and specs
"""

from __future__ import annotations

import dataclasses
import json
import re
import struct
from dataclasses import dataclass, field
from pathlib import Path

from .errors import Loc, PyanttError
from .ir import (
    LOOP_ACC,
    LOOP_CAP,
    LOOP_ELEM,
    LOOP_FUEL,
    LOOP_REST,
    LOOP_SRC,
    AnttRef,
    Expr,
    Function,
    ListLoopHelper,
    LoopHelper,
    Sort,
    SpecDecl,
    Ty,
    WhileLoopHelper,
    dead_expr,
    ty_of_sort,
)

# `param_names` key for a `while` worker's fuel binder — an impossible
# python identifier, so it can't collide with a state variable.
_WHILE_FUEL = "!fuel"

# AnTT keywords a generated name must avoid.
ANTT_KEYWORDS = frozenset(
    """
    data record mod use from where let in unfolding abbrev instance pub mutual
    open ruleset syntax import as if then else with for while return def class
    lambda and or not is True False None tt Unit absurd dec elim open'
    """.split()
)

_ARITH_OPS = {"+": "◌+◌", "-": "◌-◌", "*": "◌*◌", "//": "◌/◌", "%": "◌%◌", "**": "◌^◌"}
_INFIX = {"+": "+", "-": "-", "*": "*", "//": "/", "%": "%", "**": "^", "&&": "&&", "||": "||"}
_INT_TESTS = {"<": "ltb", "<=": "leb", ">": "ltb", ">=": "leb", "==": "eqb"}

# antt surface name -> defining module
_MODULE_OF = {
    "ℤ": "native.Int", "of_nat": "native.Int", "neg_of_nat": "native.Int",
    "neg": "native.Int", "𝟘": "native.Int", "𝟙": "native.Int",
    "ltb": "native.Int", "leb": "native.Int", "eqb": "native.Int",
    "linear": "native.Int", "division": "native.Int",
    "◌+◌": "native.Int", "◌-◌": "native.Int", "◌*◌": "native.Int",
    "◌/◌": "native.Int", "◌%◌": "native.Int", "◌^◌": "native.Int",
    "◌<◌": "native.Int", "◌≤◌": "native.Int",
    "up": "native.Int", "one_part": "native.Int",
    "mod-lt-abs": "native.Int", "mod_nonneg": "native.Int",
    "abs_of_nonneg": "native.Int",
    "ℕ": "Prim.Native.Nat", "zero": "Prim.Native.Nat", "suc": "Prim.Native.Nat",
    "Bool": "std.Bool", "true": "std.Bool", "false": "std.Bool",
    "cond": "std.Bool", "not": "std.Bool", "beq": "std.Bool",
    "◌&&◌": "std.Bool", "◌||◌": "std.Bool",
    "Option": "std.Option", "Option-elim": "std.Option",
    "some": "std.Option", "none": "std.Option", "get_or": "std.Option",
    "List": "std.List", "[]": "std.List", "◌∷◌": "std.List",
    "◌++◌": "std.List",
    "append-nil": "std.List", "append_assoc": "std.List",
    "length": "native.List", "get_elem?": "native.List",
    "take": "native.List", "drop": "native.List", "set": "native.List",
    "lengths": "native.List", "elements": "native.List",
    "◌≡◌": "std.Path", "sym": "std.Path",
    "◌⊎◌": "std.Logic", "◌↔◌": "std.Logic",
    # RattleIeee (vendored IEEE-754 binary64 model)
    "Float": "RattleIeee.Float", "binary64": "RattleIeee.Float",
    "of_bits": "RattleIeee.Bits",
    "add": "RattleIeee.Arithmetic", "sub": "RattleIeee.Arithmetic",
    "mul": "RattleIeee.Arithmetic", "div": "RattleIeee.Arithmetic",
    "lt": "RattleIeee.Compare", "le": "RattleIeee.Compare",
    "eq": "RattleIeee.Compare", "ne": "RattleIeee.Compare",
}

# antt name -> (module, real name) for imports that must be renamed:
# `neg` exists in both native.Int (ℤ) and RattleIeee.Float; float negation
# is imported as `fneg`. `◌≤◌` on native ℕ (Prim.Native.Nat) comes in as
# `◌≤ₙ◌` so it can't clash with the ℤ `◌≤◌`. `get_or` exists in both
# std.Option (used for Option-elim defaulting) and native.List — the
# list one is imported as `lget_or`.
_IMPORT_ALIAS = {
    "fneg": ("RattleIeee.Float", "neg"),
    "◌≤ₙ◌": ("Prim.Native.Nat", "◌≤◌"),
    "lget_or": ("native.List", "get_or"),
}

_FLOAT_BINOP_FN = {"+": "add", "-": "sub", "*": "mul", "/": "div"}
_FLOAT_CMP_FN = {"<": "lt", "<=": "le", ">": "lt", ">=": "le", "==": "eq", "!=": "ne"}


def sanitize(name: str, used: set[str]) -> str:
    """Map a Python identifier to a safe AnTT name."""
    candidate = name
    if not candidate or candidate[0].isdigit() or candidate in ANTT_KEYWORDS or not all(
        c.isalnum() or c == "_" for c in candidate
    ):
        candidate = f"v_{name}"
    base = candidate
    i = 0
    while candidate in used:
        i += 1
        candidate = f"{base}_{i}"
    used.add(candidate)
    return candidate


@dataclass
class _RenderCtx:
    fn_name: str
    param_names: dict[str, str]  # python name -> antt name
    holes: bool = False  # emit `?<spec>` holes instead of tactic proofs
    imports: dict[str, set[str]] = field(default_factory=dict)
    module_fns: dict[str, Function] = field(default_factory=dict)  # python name -> Function
    antt_names: dict[str, str] = field(default_factory=dict)  # python fn name -> antt name
    spec_names: dict[str, str] = field(default_factory=dict)  # python fn name -> its spec's name
    loop_helpers: dict[str, "LoopHelper | ListLoopHelper | WhileLoopHelper"] = field(default_factory=dict)
    loop_names: dict[str, str] = field(default_factory=dict)  # helper id -> antt name
    loop_spec_names: dict[str, str] = field(default_factory=dict)  # helper id -> spec name
    shadow_names: dict[tuple[str, int], str] = field(default_factory=dict)  # (helper id, acc j) -> E name
    # helper id -> (preservation name, decrease name) for `while` helpers
    while_aux_names: dict[str, tuple[str, str]] = field(default_factory=dict)
    antt_ref_mods: dict[str, str] = field(default_factory=dict)  # resolved path -> qualified module
    # @pa.spec/@pa.lemma decls of this module:
    spec_abbrev_names: dict[str, str] = field(default_factory=dict)  # spec emitted name -> abbrev antt name
    spec_bodies: dict[str, "SpecDecl"] = field(default_factory=dict)  # emitted name -> decl (specref chasing)
    # tactic entries contributed by @pa.lemma: (entry name, ext module or
    # None for a same-module generated proof decl). Emission order = the
    # lemmas' source order; while a lemma's own proof renders, this holds
    # only the earlier entries (no self-reference).
    lemmas: list[tuple[str, str | None]] = field(default_factory=list)
    # recursion encoding (set while rendering a recursive fn's worker):
    self_pyname: str = ""  # python name of the recursive function
    worker_name: str = ""  # antt name of its fuel-taking worker `f_rec`
    fuel_name: str = ""  # antt name of the fuel binder in scope ("" = none)
    # `result` renders `f <params>` — the param binders only (forall
    # binders pushed into `param_names` during rendering must not leak in).
    result_args: str = ""

    def use(self, antt_name: str) -> None:
        if antt_name in _IMPORT_ALIAS:
            module, real = _IMPORT_ALIAS[antt_name]
            self.imports.setdefault(module, set()).add(f"{real} as {antt_name}")
            return
        module = _MODULE_OF.get(antt_name)
        if module is None:
            return  # prelude names need no import
        self.imports.setdefault(module, set()).add(antt_name)

    def use_ext(self, module: str, name: str) -> None:
        """`from <module> use <name>` for a `pa.antt`-mounted library."""
        self.imports.setdefault(module, set()).add(name)


class _Renderer:
    def __init__(self) -> None:
        self.ctx: _RenderCtx | None = None

    # -- expressions ----------------------------------------------------

    def render(self, e: Expr) -> str:
        assert self.ctx is not None
        kind = e.kind
        if kind == "const":
            v = e.value
            if e.sort is Sort.FLOAT:
                # Python float IS binary64: emit the exact bits as `of_bits`.
                bits = int.from_bytes(struct.pack(">d", float(v)), "big")
                self.ctx.use("of_bits")
                self.ctx.use("binary64")
                return f"of_bits binary64 {bits}"
            if e.sort is Sort.INT:
                if v == 0:
                    self.ctx.use("𝟘")
                    return "𝟘"
                if v == 1:
                    self.ctx.use("𝟙")
                    return "𝟙"
                if v > 1:
                    self.ctx.use("of_nat")
                    return f"of_nat {v}"
                self.ctx.use("neg_of_nat")
                return f"neg_of_nat {-v}"
            self.ctx.use("true" if v else "false")
            return "true" if v else "false"
        if kind == "nconst":
            return str(int(e.value))  # ℕ numeral: `^`'s exponent
        if kind == "pconst":
            return "Unit {0}" if e.value else "⊥"
        if kind == "var":
            return self.ctx.param_names[str(e.value)]
        if kind == "anttref":
            # `pa.antt(path, decl)(args)` — emit `decl args…` verbatim; the
            # decl's module (resolved and mounted by render_project) is
            # imported and the decl named on the spec's `unfolding` line.
            ref = e.value
            assert isinstance(ref, AnttRef)
            self.ctx.use_ext(self.ctx.antt_ref_mods[ref.path], ref.decl)
            if not e.children:
                return ref.decl
            return f"{ref.decl} {self._app_args(e.children)}"
        if kind == "specref":
            # `name(args)` — an applied @pa.spec/@pa.lemma abbrev.
            name = self.ctx.spec_abbrev_names[str(e.value)]
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "call":
            # Inside a recursive worker a self-call is `f_rec <fuel> args`.
            if e.value == self.ctx.self_pyname and self.ctx.fuel_name:
                name = self.ctx.worker_name
                args = self._app_args(e.children)
                return f"{name} {self.ctx.fuel_name} {args}".rstrip()
            name = self.ctx.antt_names[str(e.value)]
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "loopcall":
            name = self.ctx.loop_names[str(e.value)]
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "shadowcall":
            # a generated list-fold shadow `E_j` — value is (helper id, j)
            name = self.ctx.shadow_names[(str(e.value[0]), e.value[1])]
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "proj":
            return f"({self.render(e.children[0])}).{e.value}"
        if kind == "tonat":
            self.ctx.use("up")
            return f"up ({self.render(e.children[0])})"
        if kind == "ofnat":
            self.ctx.use("of_nat")
            return f"of_nat ({self.render(e.children[0])})"
        if kind == "result":
            args = self.ctx.result_args
            if self.ctx.fuel_name:
                # worker spec: `result` means `f_rec <fuel> <params>`
                args = f"{self.ctx.fuel_name} {args}".rstrip()
            return f"{self.ctx.fn_name} {args}".rstrip()
        if kind == "old":
            return self.render(e.children[0])
        if kind == "neg":
            if e.sort is Sort.FLOAT:
                self.ctx.use("fneg")
                return f"fneg ({self.render(e.children[0])})"
            self.ctx.use("neg")
            return f"neg ({self.render(e.children[0])})"
        if kind == "not":
            self.ctx.use("not")
            return f"not ({self.render(e.children[0])})"
        if kind == "binop":
            op = str(e.value)
            if e.sort is Sort.FLOAT:
                fn = _FLOAT_BINOP_FN[op]
                self.ctx.use(fn)
                self.ctx.use("binary64")
                return f"({fn} binary64 ({self.render(e.children[0])}) ({self.render(e.children[1])}))"
            if e.sort is Sort.INT:
                self.ctx.use(_ARITH_OPS[op])
            else:
                self.ctx.use("◌&&◌" if op == "&&" else "◌||◌")
            return f"({self.render(e.children[0])} {_INFIX[op]} {self.render(e.children[1])})"
        if kind == "cmp":
            return self._render_cmp(e)
        if kind == "tuple":
            parts = []
            for c in e.children:
                s = self.render(c)
                if " " in s and not s.startswith("("):
                    s = f"({s})"
                parts.append(s)
            return "(" + ", ".join(parts) + ")"
        if kind == "some":
            self.ctx.use("some")
            s = self.render(e.children[0])
            if " " in s and not s.startswith("("):
                s = f"({s})"
            return f"some {s}"
        if kind == "none":
            self.ctx.use("none")
            return "none"
        if kind == "list":
            self.ctx.use("[]")
            self.ctx.use("◌∷◌")
            if not e.children:
                return "[]"
            parts = []
            for c in e.children:
                s = self.render(c)
                if " " in s and not s.startswith("("):
                    s = f"({s})"
                parts.append(s)
            # AnTT bracket syntax needs spaces inside: `[ a, b ]`
            return "[ " + ", ".join(parts) + " ]"
        if kind == "append":
            self.ctx.use("◌++◌")
            return f"({self.render(e.children[0])} ++ {self.render(e.children[1])})"
        if kind == "len":
            self.ctx.use("of_nat")
            self.ctx.use("length")
            return f"of_nat (length ({self.render(e.children[0])}))"
        if kind == "getelem":
            # `xs[i]` in contracts: `get_elem? xs (up i)` — Option-sorted
            self.ctx.use("get_elem?")
            self.ctx.use("up")
            return (
                f"get_elem? ({self.render(e.children[0])}) "
                f"(up ({self.render(e.children[1])}))"
            )
        if kind == "getor":
            # last-element read of a recomputed var: `get_or xs (up i) d`
            self.ctx.use("lget_or")
            self.ctx.use("up")
            return (
                f"lget_or ({self.render(e.children[0])}) "
                f"(up ({self.render(e.children[1])})) ({self.render(e.children[2])})"
            )
        if kind == "take":
            # penultimate-prefix `take (up i) xs` (native.List takes ℕ first)
            self.ctx.use("take")
            self.ctx.use("up")
            return (
                f"take (up ({self.render(e.children[1])})) "
                f"({self.render(e.children[0])})"
            )
        if kind == "oget":
            # `get_or o d` — Option payload extraction for the body-level
            # `==` decider; `d` is a dead value read only under `some`.
            self.ctx.use("get_or")
            return f"get_or ({self.render(e.children[0])}) ({self.render(e.children[1])})"
        if kind == "isnone":
            self.ctx.use("Option-elim")
            c = self.render(e.children[0])
            if " " in c and not c.startswith("("):
                c = f"({c})"
            self.ctx.use("true")
            self.ctx.use("false")
            if e.value == "is_none":
                return f"Option-elim ({c}) true (λ _a. false)"
            return f"Option-elim ({c}) false (λ _a. true)"
        if kind == "ite":
            self.ctx.use("cond")
            c, t, el = (self.render(x) for x in e.children)
            return f"cond ({c}) ({t}) ({el})"
        if kind == "pand":
            return f"({self.render(e.children[0])} × {self.render(e.children[1])})"
        if kind == "por":
            self.ctx.use("◌⊎◌")
            return f"({self.render(e.children[0])} ⊎ {self.render(e.children[1])})"
        if kind == "pnot":
            return f"¬ ({self.render(e.children[0])})"
        if kind == "coerce":
            self.ctx.use("◌≡◌")
            self.ctx.use("true")
            return f"({self.render(e.children[0])} ≡ true)"
        if kind == "forall":
            # `all(P for i in pa.range(lo, hi))` — bounded quantification
            # is a dependent product: `(i : ℤ) → lo ≤ i → i < hi → P`.
            # The binder scopes over `body` only — lo/hi render in the
            # enclosing scope.
            lo, hi, body = e.children
            key = str(e.value)
            ctx = self.ctx
            lo_s, hi_s = self.render(lo), self.render(hi)
            b = sanitize(key or "i", self._binder_taken())
            old = ctx.param_names.get(key)
            ctx.param_names[key] = b
            try:
                body_s = self.render(body)
            finally:
                if old is None:
                    del ctx.param_names[key]
                else:
                    ctx.param_names[key] = old
            ctx.use("ℤ")
            ctx.use("◌≤◌")
            ctx.use("◌<◌")
            return (
                f"(({b} : ℤ) → ({lo_s} ≤ {b}) → ({b} < {hi_s}) → ({body_s}))"
            )
        if kind == "all":
            parts = [self.render(c) for c in e.children]
            if not parts:
                return "Unit {0}"
            return f"({' × '.join(parts)})"
        if kind == "any":
            parts = [self.render(c) for c in e.children]
            if not parts:
                return "⊥"
            acc = parts[-1]
            self.ctx.use("◌⊎◌")
            for p in reversed(parts[:-1]):
                acc = f"({p} ⊎ {acc})"
            return acc
        raise PyanttError(f"cannot render IR node {kind!r}", e.loc)

    def _binder_taken(self) -> set[str]:
        """Names a `forall` binder must not shadow: everything in scope —
        params, enclosing binders and every emitted decl name (the
        function's own name included: `result` renders as `f args`)."""
        ctx = self.ctx
        assert ctx is not None
        taken = set(ctx.param_names.values())
        for m in (
            ctx.antt_names,
            ctx.spec_names,
            ctx.loop_names,
            ctx.loop_spec_names,
            ctx.spec_abbrev_names,
        ):
            taken.update(m.values())
        taken.update(ctx.shadow_names.values())
        taken.update((ctx.fn_name, ctx.worker_name))
        taken.discard("")
        return taken

    def _app_args(self, children: tuple[Expr, ...]) -> str:
        """Function-application arguments, space-separated.

        AnTT application binds tight: a non-atomic render (`of_nat 2`,
        `g x`, `neg (y)`) needs parens or `f of_nat 2` would mis-parse as
        `(f of_nat) 2`.
        """
        args = []
        for c in children:
            s = self.render(c)
            if " " in s and not s.startswith("("):
                s = f"({s})"
            args.append(s)
        return " ".join(args)

    def _render_cmp(self, e: Expr) -> str:
        assert self.ctx is not None
        op = str(e.value)
        left, right = e.children
        l, r = self.render(left), self.render(right)

        if e.sort is Sort.BOOL:
            # body-level comparison -> Bool
            child_sort = left.sort
            if child_sort is Sort.FLOAT:
                fn = _FLOAT_CMP_FN[op]
                self.ctx.use(fn)
                args = (l, r) if op in ("<", "<=", "==", "!=") else (r, l)
                return f"{fn} ({args[0]}) ({args[1]})"
            if child_sort is Sort.INT:
                test = {"<": "ltb", "<=": "leb", ">": "ltb", ">=": "leb", "==": "eqb", "!=": "eqb"}[op]
                self.ctx.use(test)
                args = (l, r) if op in ("<", "<=", "==", "!=") else (r, l)
                out = f"{test} ({args[0]}) ({args[1]})"
            elif child_sort is Sort.BOOL:
                self.ctx.use("beq")
                out = f"beq ({l}) ({r})"
            else:
                raise PyanttError(
                    f"no Bool-valued equality on sort {child_sort.value} "
                    "(the frontend should have rejected this)",
                    e.loc,
                )
            if op == "!=":
                self.ctx.use("not")
                return f"not ({out})"
            return out

        # contract-level comparison -> proposition
        child_sort = left.sort
        if op in ("<", "<=", ">", ">="):
            self.ctx.use("◌<◌" if op in ("<", ">") else "◌≤◌")
            sym = "<" if op in ("<", ">") else "≤"
            a, b = (l, r) if op in ("<", "<=") else (r, l)
            return f"({a} {sym} {b})"
        # == / !=
        if child_sort is Sort.PROP:
            self.ctx.use("◌↔◌")
            base = f"({l} ↔ {r})"
        else:
            self.ctx.use("◌≡◌")
            base = f"({l} ≡ {r})"
        if op == "!=":
            return f"¬ {base}"
        return base

    # -- declarations ---------------------------------------------------

    def _spec_unfolds(self, fn: Function) -> list[str]:
        """`pa.antt` decls to name on this spec's `unfolding` line:
        direct references plus references inside called functions'
        contracts (callee requires/ensures are instantiated into this
        spec's `let` bindings) and inside applied @pa.spec bodies."""
        trees = [*fn.requires, *fn.ensures]
        for callee in fn.calls:
            cf = self.ctx.module_fns.get(callee)  # type: ignore[union-attr]
            if cf is not None:
                trees += [*cf.requires, *cf.ensures]
        trees += self._spec_bodies(trees)
        return _ext_decls(*trees)

    def _spec_bodies(self, trees: list[Expr]) -> list[Expr]:
        """Bodies of the @pa.spec/@pa.lemma abbrevs applied in `trees`
        (transitively — a spec may apply another spec)."""
        out: list[Expr] = []
        seen: set[str] = set()

        def walk(e: Expr) -> None:
            if e.kind == "specref":
                name = str(e.value)
                if name not in seen:
                    seen.add(name)
                    decl = self.ctx.spec_bodies.get(name)
                    if decl is not None:
                        out.append(decl.body)
                        walk(decl.body)
            for c in e.children:
                walk(c)

        for t in trees:
            walk(t)
        return out

    def _lemma_entries(self) -> list[str]:
        """Tactic-list entries contributed by the module's @pa.lemma decls:
        proof-decl names — generated `x_proof` decls or `proof=` externals
        (whose module is imported via `use_ext`)."""
        out: list[str] = []
        for name, mod in self.ctx.lemmas:
            if mod is not None:
                self.ctx.use_ext(mod, name)
            out.append(name)
        return out

    def _register_tactic_imports(self, text: str) -> None:
        """`tactics=` text is emitted verbatim — scan it for names that
        need a `use` line: bundled-lib rulesets/lemmas (`_MODULE_OF`) and
        external @pa.lemma proof decls (`ctx.lemmas`)."""
        lemma_mods = {name: mod for name, mod in self.ctx.lemmas}
        for tok in re.split(r"[^\w'\-]+", text):
            if not tok:
                continue
            if tok in _MODULE_OF:
                self.ctx.use(tok)
            mod = lemma_mods.get(tok)
            if mod is not None:
                self.ctx.use_ext(mod, tok)

    def render_spec_decl(
        self,
        decl: "SpecDecl",
        abbrev_name: str,
        proof_name: str | None,
        param_names: dict[str, str],
    ) -> str:
        """Emit the `abbrev pub <name>` proposition decl — and for a lemma
        without `proof=`, its `<name>_proof` decl proven by the cascade
        (earlier lemmas are available to it as tactic entries)."""
        assert self.ctx is not None
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        lines: list[str] = []
        if decl.loc:
            lines.append(f"-- {decl.module}.py:{decl.loc.line} @pa.{decl.kind}")
        tys = [self._ty(p.ty) for p in decl.params]
        tys.append("Type 0")
        lines.append(f"abbrev pub {abbrev_name} : {' → '.join(tys)}")
        self.ctx.fn_name = abbrev_name  # `pa.var.result` can't appear (frontend rejects)
        binders = " ".join(param_names[p.name] for p in decl.params)
        lines.append(f"{abbrev_name} {binders} = ({self.render(decl.body)})".rstrip())
        lines.append("")
        if decl.kind == "lemma" and proof_name is not None:
            telescope = [
                f"({param_names[p.name]} : {self._ty(p.ty)})" for p in decl.params
            ]
            app = f"{abbrev_name} {binders}".rstrip()
            lines.append(f"pub {proof_name} : {' → '.join(telescope)} → {app}" if telescope
                         else f"pub {proof_name} : {app}")
            if self.ctx.holes:
                lines.append(f"{proof_name} {binders} = ?{proof_name}".rstrip())
            else:
                trees = [decl.body]
                sets = self._arith_args(trees, []) 
                lst = f"({', '.join(sets)})"
                lines.append(
                    f"{proof_name} {binders} = "
                    f"first_of (omega {lst}, grind {lst})".rstrip()
                )
            lines.append("")
        return "\n".join(lines)

    def _ty(self, ty: Ty) -> str:
        if ty.kind == "int":
            self.ctx.use("ℤ")  # type: ignore[union-attr]
            return "ℤ"
        if ty.kind == "float":
            self.ctx.use("Float")  # type: ignore[union-attr]
            return "Float"
        if ty.kind == "bool":
            self.ctx.use("Bool")  # type: ignore[union-attr]
            return "Bool"
        if ty.kind == "tuple":
            # AnTT `×` is a flat n-ary product — `tuple[tuple[int]]` still
            # needs parens around each element type for legibility.
            return "(" + " × ".join(self._ty(a) for a in ty.args) + ")"
        if ty.kind == "option":
            if not ty.args:
                raise PyanttError(
                    "cannot render `Optional[?]` — the element type is unknown"
                )
            self.ctx.use("Option")  # type: ignore[union-attr]
            inner = self._ty(ty.args[0])
            if " " in inner and not inner.startswith("("):
                inner = f"({inner})"
            return f"Option {inner}"
        if ty.kind == "list":
            if not ty.args:
                raise PyanttError(
                    "cannot render `list[?]` — the element type is unknown"
                )
            self.ctx.use("List")  # type: ignore[union-attr]
            inner = self._ty(ty.args[0])
            if " " in inner and not inner.startswith("("):
                inner = f"({inner})"
            return f"List {inner}"
        raise PyanttError(f"cannot render type kind {ty.kind!r}")

    def render_function(
        self, fn: Function, antt_name: str, spec_name: str, param_names: dict[str, str]
    ) -> str:
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        self.ctx.self_pyname = ""
        self.ctx.fuel_name = ""

        lines: list[str] = []
        if fn.loc:
            lines.append(f"-- {fn.module}.py:{fn.loc.line} `{fn.name}`")
        # signature: anonymous telescope of param types -> return type
        tys = [self._ty(p.ty) for p in fn.params]
        tys.append(self._ty(fn.return_ty))
        sig = " → ".join(tys) if tys else "Unit"
        lines.append(f"{antt_name} : {sig}")
        if fn.params:
            binders = " ".join(param_names[p.name] for p in fn.params)
            lines.append(f"{antt_name} {binders} = {self.render(fn.body)}")
        else:
            lines.append(f"{antt_name} = {self.render(fn.body)}")
        lines.append("")

        # spec: (params) → [requires →]* ensures
        telescope: list[str] = [f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params]
        for req in fn.requires:
            telescope.append(f"({self.render(req)})")
        goal = self._ensures_goal(fn)
        spec_sig = " → ".join([*telescope, goal])
        lines.append(f"{spec_name} : {spec_sig}")
        unfold_names = [antt_name]
        for h in fn.loops:
            unfold_names.append(self.ctx.loop_names[h.id])
        # `Option-elim` is unfoldable: spec goals reduce through a body's
        # `x is None` test only when it's named on the unfolding line.
        if any(
            _expr_has_kind(t, "isnone")
            for t in (fn.body, *fn.requires, *fn.ensures)
        ):
            unfold_names.append("Option-elim")
            self.ctx.use("Option-elim")
        # `pa.antt` decls are opaque by default: naming them opens them
        # for this spec (they must be declared `unfoldable pub`).
        unfold_names.extend(self._spec_unfolds(fn))
        lines.append(f"unfolding {' '.join(unfold_names)}")
        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(self.ctx.antt_names.values())
        for _ in fn.requires:
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        proof = self._proof(fn, spec_name, taken)
        lines.append(f"{spec_name} {' '.join(clause_args)} = {proof}".rstrip())
        lines.append("")
        return "\n".join(lines)

    def render_loop_helper(
        self,
        h: LoopHelper,
        antt_name: str,
        spec_name: str,
        param_names: dict[str, str],
    ) -> str:
        """Render a generated loop helper and its spec — clause-style
        recursion on native-ℕ fuel (not the telescope style of
        `render_function`).

        ```antt
        L : ℕ → capTys… → ℤ… → ℤ            -- or ℤ × ℤ for multi-acc
        L zero c… a… = a…                   -- or (a, b) tuple
        L (suc f) c… a… = L f c… (a + d…)

        L_spec : (f : ℕ) → (c : T)… → (a : ℤ)… → L f c a ≡ a + of_nat f * d [× …]
        unfolding L
        L_spec zero c… a… = omega (linear)
        L_spec (suc f) c… a… = omega (linear, L_spec f c… (a + d…))
        ```

        `param_names` maps binder keys (`fuel`, `cap:<n>`, `acc:<n>`) to
        antt names — `var` nodes inside `h.deltas` render through it.
        """
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        self.ctx.self_pyname = ""
        self.ctx.fuel_name = ""
        f_name = param_names[LOOP_FUEL]
        cap_binders = [param_names[LOOP_CAP + c] for c, _ in h.caps]
        acc_binders = [param_names[LOOP_ACC + a] for a in h.accs]
        binders = " ".join(cap_binders + acc_binders)
        self.ctx.use("zero")
        self.ctx.use("suc")
        self.ctx.use("linear")

        # steps `a + d` — shared by the suc clause and the IH call
        steps = [
            Expr(
                "binop", Sort.INT, value="+",
                children=(Expr("var", Sort.INT, value=LOOP_ACC + a), d),
            )
            for a, d in zip(h.accs, h.deltas)
        ]
        step_args = " ".join(self.render(s) for s in steps)

        lines: list[str] = []
        if h.loc:
            lines.append(
                f"-- {h.owner} `for {h.i_name} in range` "
                f"(loop {h.index}, line {h.loc.line})"
            )
        self.ctx.use("ℕ")
        sig_tys = ["ℕ"]
        for _, ty in h.caps:
            sig_tys.append(self._ty(ty))
        sig_tys.extend("ℤ" for _ in h.accs)
        self.ctx.use("ℤ")
        ret = "ℤ" if len(h.accs) == 1 else "(" + " × ".join("ℤ" for _ in h.accs) + ")"
        lines.append(f"{antt_name} : {' → '.join([*sig_tys, ret])}")
        base_rhs = (
            acc_binders[0] if len(h.accs) == 1 else f"({', '.join(acc_binders)})"
        )
        lines.append(f"{antt_name} zero {binders} = {base_rhs}".rstrip())
        lines.append(
            f"{antt_name} (suc {f_name}) {binders} = "
            f"{antt_name} {f_name} {' '.join([*cap_binders, step_args])}".rstrip()
        )
        lines.append("")

        # spec: clause-style recursive proof of the affine invariant
        telescope = [f"({f_name} : ℕ)"]
        for (c, ty), name in zip(h.caps, cap_binders):
            telescope.append(f"({name} : {self._ty(ty)})")
        for a, name in zip(h.accs, acc_binders):
            telescope.append(f"({name} : ℤ)")
        fuel_v = Expr("var", Sort.NAT, value=LOOP_FUEL)
        lhs_call = Expr(
            "loopcall", Sort.INT, value=h.id,
            children=(
                fuel_v,
                *(Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps),
                *(Expr("var", Sort.INT, value=LOOP_ACC + a) for a in h.accs),
            ),
        )
        goal_exprs = [
            Expr(
                "cmp", Sort.PROP, value="==",
                children=(
                    lhs_call
                    if len(h.accs) == 1
                    else Expr.proj(lhs_call, j),
                    _loop_psi(a, d),
                ),
            )
            for j, (a, d) in enumerate(zip(h.accs, h.deltas))
        ]
        goal = (
            self.render(goal_exprs[0])
            if len(goal_exprs) == 1
            else self.render(Expr("all", Sort.PROP, children=tuple(goal_exprs)))
        )
        lines.append(f"{spec_name} : {' → '.join([*telescope, goal])}")
        lines.append(f"unfolding {antt_name}")
        holes = self.ctx.holes
        inner = "linear"
        if any(self._uses_divmod(d) for d in h.deltas):
            inner += ", division"
            self.ctx.use("division")
        entries = self._lemma_entries()
        if entries:
            inner += ", " + ", ".join(entries)
        ruleset = f"({inner})"
        if holes:
            lines.append(f"{spec_name} zero {binders} = ?{spec_name}_base".rstrip())
            lines.append(
                f"{spec_name} (suc {f_name}) {binders} = ?{spec_name}_step".rstrip()
            )
        else:
            lines.append(f"{spec_name} zero {binders} = omega {ruleset}".rstrip())
            ih = f"{spec_name} {f_name} {' '.join([*cap_binders, step_args])}".rstrip()
            lines.append(
                f"{spec_name} (suc {f_name}) {binders} = "
                f"omega {ruleset[:-1]}, {ih})".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def render_list_loop_helper(
        self,
        h: ListLoopHelper,
        antt_name: str,
        spec_name: str,
        shadow_names: dict[int, str],
        param_names: dict[str, str],
    ) -> str:
        """Render a spine-recursive `for x in xs` helper, its shadow
        functions `E_j`, and the spec — clause-style on `[]`/`∷`.

        ```antt
        L : List T → capTys… → accTys… → accTys        -- or (t1 × t2)
        L [] c… a… = a…
        L (x ∷ rest) c… a… = L rest c… (a ⊕ d…)

        E_j : List T → capTys… → accTy_j               -- shadowed accs only
        E_j [] c… = 𝟘 | []
        E_j (x ∷ rest) c… = d_j + E_j rest c…  |  d_j ++ E_j rest c…

        L_spec : (xs : List T) → (c : T)… → (a : T)… → (L xs c a).j ≡ ψ_j [×…]
        unfolding L E_j…
        L_spec [] c… a… = omega (linear) | sym (append-nil a) [per-acc tuple]
        L_spec (x ∷ rest) c… a… = omega (linear, IH) | grind (append_assoc, IH)
        ```

        `param_names` maps binder keys (`elem`, `rest`, `src`, `cap:<n>`,
        `acc:<n>`) to antt names; `shadow_names` maps acc index -> E name
        for the accs whose deltas depend on the element.
        """
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        self.ctx.self_pyname = ""
        self.ctx.fuel_name = ""

        x = param_names[LOOP_ELEM]
        rest = param_names[LOOP_REST]
        src = param_names[LOOP_SRC]
        cap_binders = [param_names[LOOP_CAP + c] for c, _ in h.caps]
        acc_binders = [param_names[LOOP_ACC + a] for a in h.accs]
        binders = " ".join(cap_binders + acc_binders)
        list_ty = self._ty(Ty.list(h.elem_ty))
        self.ctx.use("[]")
        self.ctx.use("◌∷◌")
        if any(t.kind == "int" for t in h.acc_tys):
            self.ctx.use("linear")
        if any(op == "++" for op in h.acc_ops):
            self.ctx.use("sym")
            self.ctx.use("append-nil")
            self.ctx.use("append_assoc")

        def acc_var(j: int) -> Expr:
            ty = h.acc_tys[j]
            return Expr("var", ty.sort, value=LOOP_ACC + h.accs[j], ty=ty)

        # steps `a ⊕ d` — shared by the ∷ clause and the spec's IH call
        steps = []
        for j, (op, d, ty) in enumerate(zip(h.acc_ops, h.deltas, h.acc_tys)):
            v = acc_var(j)
            if op == "++":
                steps.append(Expr("append", Sort.LIST, children=(v, d), ty=ty))
            else:
                steps.append(Expr("binop", Sort.INT, value=op, children=(v, d), ty=ty))
        step_args = " ".join(self.render(s) for s in steps)

        lines: list[str] = []
        if h.loc:
            lines.append(
                f"-- {h.owner} `for {h.x_name} in <list>` "
                f"(loop {h.index}, line {h.loc.line})"
            )
        acc_tys_s = [self._ty(t) for t in h.acc_tys]
        ret = acc_tys_s[0] if len(h.accs) == 1 else "(" + " × ".join(acc_tys_s) + ")"
        lines.append(f"{antt_name} : {' → '.join([list_ty, *(self._ty(t) for _, t in h.caps), *acc_tys_s, ret])}")
        base_rhs = acc_binders[0] if len(h.accs) == 1 else f"({', '.join(acc_binders)})"
        lines.append(f"{antt_name} [] {binders} = {base_rhs}".rstrip())
        lines.append(
            f"{antt_name} ({x} ∷ {rest}) {binders} = "
            f"{antt_name} {rest} {' '.join([*cap_binders, step_args])}".rstrip()
        )
        lines.append("")

        # shadow spec-functions `E_j` — one per element-dependent delta
        rest_var = Expr("var", Sort.LIST, value=LOOP_REST, ty=Ty.list(h.elem_ty))
        cap_vars = [
            Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps
        ]
        for j, e_name in shadow_names.items():
            sh = h.shadows[j]
            assert sh is not None
            ty = h.acc_tys[j]
            sig = " → ".join([list_ty, *(self._ty(t) for _, t in h.caps), self._ty(ty)])
            lines.append(f"{e_name} : {sig}")
            zero = Expr.list((), ty=ty) if ty.kind == "list" else Expr.const(0)
            lines.append(f"{e_name} [] {' '.join(cap_binders)} = {self.render(zero)}".rstrip())
            e_rec = Expr(
                "shadowcall", ty.sort, value=(h.id, j),
                children=(rest_var, *cap_vars), ty=ty,
            )
            if ty.kind == "list":
                e_step = Expr("append", Sort.LIST, children=(sh, e_rec), ty=ty)
            else:
                e_step = Expr("binop", Sort.INT, value="+", children=(sh, e_rec), ty=ty)
            lines.append(
                f"{e_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {self.render(e_step)}".rstrip()
            )
            lines.append("")

        # spec: clause-style recursive proof of `L xs c a ≡ a ⊕ Ψ_j` per acc
        telescope = [f"({src} : {list_ty})"]
        for (c, ty), name in zip(h.caps, cap_binders):
            telescope.append(f"({name} : {self._ty(ty)})")
        for name, tys in zip(acc_binders, acc_tys_s):
            telescope.append(f"({name} : {tys})")
        ret_ty = h.acc_tys[0] if len(h.accs) == 1 else Ty.tuple(*h.acc_tys)
        lhs_call = Expr(
            "loopcall", ret_ty.sort, value=h.id,
            children=(
                Expr("var", Sort.LIST, value=LOOP_SRC, ty=Ty.list(h.elem_ty)),
                *cap_vars,
                *(Expr("var", t.sort, value=LOOP_ACC + a, ty=t) for a, t in zip(h.accs, h.acc_tys)),
            ),
        )
        goal_exprs = [
            Expr(
                "cmp", Sort.PROP, value="==",
                children=(
                    lhs_call if len(h.accs) == 1 else Expr.proj(lhs_call, j),
                    _list_psi(h, j),
                ),
            )
            for j in range(len(h.accs))
        ]
        goal = (
            self.render(goal_exprs[0])
            if len(goal_exprs) == 1
            else self.render(Expr("all", Sort.PROP, children=tuple(goal_exprs)))
        )
        lines.append(f"{spec_name} : {' → '.join([*telescope, goal])}")
        lines.append(f"unfolding {' '.join([antt_name, *shadow_names.values()])}")
        holes = self.ctx.holes
        if holes:
            lines.append(f"{spec_name} [] {binders} = ?{spec_name}_base".rstrip())
            lines.append(
                f"{spec_name} ({x} ∷ {rest}) {binders} = ?{spec_name}_step".rstrip()
            )
        else:
            ih = f"{spec_name} {rest} {' '.join([*cap_binders, step_args])}".rstrip()
            lin = "linear"
            entries = self._lemma_entries()
            if entries:
                lin += ", " + ", ".join(entries)
            base_ps, step_ps = [], []
            for j in range(len(h.accs)):
                if h.acc_tys[j].kind == "list":
                    base_ps.append(f"sym (append-nil {acc_binders[j]})")
                    step_ps.append(
                        f"grind (append_assoc"
                        + (", " + ", ".join(entries) if entries else "")
                        + f", {ih})"
                    )
                else:
                    base_ps.append(f"omega ({lin})")
                    step_ps.append(f"omega ({lin}, {ih})")
            base = base_ps[0] if len(base_ps) == 1 else f"({', '.join(base_ps)})"
            step = step_ps[0] if len(step_ps) == 1 else f"({', '.join(step_ps)})"
            lines.append(f"{spec_name} [] {binders} = {base}".rstrip())
            lines.append(
                f"{spec_name} ({x} ∷ {rest}) {binders} = {step}".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def render_while_helper(
        self,
        h: WhileLoopHelper,
        antt_name: str,
        spec_name: str,
        pres_name: str,
        dec_name: str,
        param_names: dict[str, str],
        fuel_name: str,
    ) -> str:
        """Render a `while` helper: the fuel-recursive worker `W`, the
        preservation and decrease obligation decls, and `W_spec` — the
        clause-style proof that the invariant plus negated exit condition
        hold of `W k <state>` whenever `k` exceeds the measure.

        ```antt
        W : ℕ → capTys… → accTys… → accTys        -- or (t1 × t2)
        W zero c… a… = (a…)
        W (suc k) c… a… = cond (test) (W k c… σ…) (a…)

        W_pres : state… → I → C → I[a ↦ σ]
        W_dec  : state… → I → C → (𝟙 ≤ m) × (m[a ↦ σ] < m)

        W_spec : (k : ℕ) → state… → (up m ≤ₙ k) → I → (I × ¬C)[a ↦ W k …]
        unfolding W
        W_spec zero c… a…    = first_of (omega (…, W_dec…, W_pres…), grind (…))
        W_spec (suc k) c… a… = first_of (omega (…, IH, …), grind (…))
        ```

        `param_names` maps the python state names (caps and accs — the
        `var` values in `h.cond`/`h.steps`/`h.invariant`/`h.measure`) to
        antt binder names; `param_names[_WHILE_FUEL]` maps the fuel
        binder key.
        """
        assert self.ctx is not None
        ctx = self.ctx
        ctx.fn_name = antt_name
        ctx.param_names = param_names
        ctx.result_args = ""
        ctx.self_pyname = ""
        ctx.fuel_name = ""
        param_names[_WHILE_FUEL] = fuel_name
        ctx.use("ℕ")
        ctx.use("zero")
        ctx.use("suc")
        ctx.use("cond")

        cap_binders = [param_names[c] for c, _ in h.caps]
        acc_binders = [param_names[a] for a, _ in h.accs]
        binders = " ".join(cap_binders + acc_binders)
        state_rhs = acc_binders[0] if len(h.accs) == 1 else f"({', '.join(acc_binders)})"
        state_tele = [
            f"({param_names[c]} : {self._ty(t)})" for c, t in h.caps
        ] + [
            f"({param_names[a]} : {self._ty(t)})" for a, t in h.accs
        ]

        # substitutions used by the obligations:
        #   step_map: invariant/measure at the *next* state (accs ↦ σ)
        #   post_map: at the helper's result (accs ↦ (W k state).j)
        step_map: dict[str, Expr] = {
            c: Expr.var(c, t) for c, t in h.caps
        }
        step_map.update(
            {a: s for (a, _), s in zip(h.accs, h.steps)}
        )
        fuel_var = Expr("var", Sort.NAT, value=_WHILE_FUEL)
        ret_ty = (
            h.accs[0][1] if len(h.accs) == 1 else Ty.tuple(*(t for _, t in h.accs))
        )
        w_app = Expr(
            "loopcall", ret_ty.sort, value=h.id,
            children=(
                fuel_var,
                *(Expr.var(c, t) for c, t in h.caps),
                *(Expr.var(a, t) for a, t in h.accs),
            ),
            ty=ret_ty,
        )
        post_map: dict[str, Expr] = {
            c: Expr.var(c, t) for c, t in h.caps
        }
        post_map.update(
            {
                a: (w_app if len(h.accs) == 1 else Expr.proj(w_app, j))
                for j, (a, _) in enumerate(h.accs)
            }
        )
        c_prop = _bool_prop(h.cond, True)
        not_c_prop = _bool_prop(h.cond, False)
        i_step = _subst_contract(h.invariant, step_map, h.cond)
        m_step = _subst_contract(h.measure, step_map, h.cond)
        i_post = _subst_contract(h.invariant, post_map, h.cond)
        exit_post = _subst_contract(not_c_prop, post_map, h.cond)
        post = Expr("all", Sort.PROP, children=(i_post, exit_post))

        lines: list[str] = []
        if h.loc:
            lines.append(
                f"-- {h.owner} `while` `{h.label}` "
                f"(loop {h.index}, line {h.loc.line})"
            )
        acc_tys_s = [self._ty(t) for _, t in h.accs]
        ret = acc_tys_s[0] if len(h.accs) == 1 else "(" + " × ".join(acc_tys_s) + ")"
        sig_tys = ["ℕ", *(self._ty(t) for _, t in h.caps), *acc_tys_s, ret]
        lines.append(f"{antt_name} : {' → '.join(sig_tys)}")
        lines.append(f"{antt_name} zero {binders} = {state_rhs}".rstrip())
        step_args = self._app_args(h.steps)
        rec_app = (
            f"{antt_name} {fuel_name} "
            f"{' '.join([*cap_binders, step_args])}".rstrip()
        )
        lines.append(
            f"{antt_name} (suc {fuel_name}) {binders} = "
            f"cond ({self.render(h.cond)}) ({rec_app}) ({state_rhs})".rstrip()
        )
        lines.append("")

        holes = ctx.holes
        inv_unfolds = _ext_decls(h.invariant, h.measure, c_prop)

        # preservation: `I ∧ C ⇒ I[a ↦ σ]`
        h1 = self._hyp_name(set(param_names.values()) | {pres_name})
        h2 = self._hyp_name(set(param_names.values()) | {pres_name, h1})
        lines.append(
            f"{pres_name} : "
            f"{' → '.join([*state_tele, f'({self.render(h.invariant)})', f'({self.render(c_prop)})'])}"
            f" → ({self.render(i_step)})"
        )
        if inv_unfolds:
            lines.append(f"unfolding {' '.join(inv_unfolds)}")
        if holes:
            lines.append(f"{pres_name} {binders} {h1} {h2} = ?{pres_name}".rstrip())
        else:
            sets = self._arith_args([h.invariant, c_prop, i_step], [])
            lst = f"({', '.join(sets)})"
            lines.append(
                f"{pres_name} {binders} {h1} {h2} = "
                f"first_of (omega {lst}, grind {lst})".rstrip()
            )
        lines.append("")

        # decrease: `I ∧ C ⇒ 1 ≤ m ∧ m[a ↦ σ] < m`
        dec_goal = Expr(
            "all", Sort.PROP,
            children=(
                Expr("cmp", Sort.PROP, value="<=",
                     children=(Expr.const(1), h.measure)),
                Expr("cmp", Sort.PROP, value="<",
                     children=(m_step, h.measure)),
            ),
        )
        lines.append(
            f"{dec_name} : "
            f"{' → '.join([*state_tele, f'({self.render(h.invariant)})', f'({self.render(c_prop)})'])}"
            f" → ({self.render(dec_goal)})"
        )
        if inv_unfolds:
            lines.append(f"unfolding {' '.join(inv_unfolds)}")
        if holes:
            lines.append(f"{dec_name} {binders} {h1} {h2} = ?{dec_name}".rstrip())
        else:
            sets = self._arith_args(
                [h.invariant, c_prop, h.measure, m_step, dec_goal], []
            )
            lst = f"({', '.join(sets)})"
            lines.append(
                f"{dec_name} {binders} {h1} {h2} = "
                f"first_of (omega {lst}, grind {lst})".rstrip()
            )
        lines.append("")

        # worker spec: fuel premise + invariant in, invariant ∧ ¬cond out
        ctx.use("up")
        ctx.use("◌≤ₙ◌")
        fuel_prem = f"(up ({self.render(h.measure)}) ≤ₙ {fuel_name})"
        lines.append(
            f"{spec_name} : ({fuel_name} : ℕ) → "
            f"{' → '.join(state_tele)} → {fuel_prem} → "
            f"({self.render(h.invariant)}) → ({self.render(post)})"
        )
        lines.append(
            f"unfolding {' '.join([antt_name, *inv_unfolds])}"
        )
        pres_app = f"{pres_name} {binders}".rstrip()
        dec_app = f"{dec_name} {binders}".rstrip()
        ih = (
            f"{spec_name} {fuel_name} "
            f"{' '.join([*cap_binders, step_args])}".rstrip()
        )
        if holes:
            lines.append(
                f"{spec_name} zero {binders} = ?{spec_name}_base".rstrip()
            )
            lines.append(
                f"{spec_name} (suc {fuel_name}) {binders} = "
                f"?{spec_name}_step".rstrip()
            )
        else:
            sets = self._arith_args(
                [h.invariant, c_prop, not_c_prop, h.measure, m_step, post],
                [h.measure, m_step],
            ) + [dec_app, pres_app]
            lines.append(
                f"{spec_name} zero {binders} = "
                f"first_of (omega ({', '.join(sets)}), grind ({', '.join(sets)}))".rstrip()
            )
            step_sets = [*sets, ih]
            lines.append(
                f"{spec_name} (suc {fuel_name}) {binders} = "
                f"first_of (omega ({', '.join(step_sets)}), grind ({', '.join(step_sets)}))".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def render_rec_function(
        self,
        fn: Function,
        antt_name: str,
        spec_name: str,
        worker_name: str,
        worker_spec_name: str,
        size_names: list[str],
        param_names: dict[str, str],
        fuel_name: str,
    ) -> str:
        """Recursive function: fuel recursion on native ℕ (the same
        pattern `render_loop_helper` uses for bounded loops).

        `f p = <body with f(args')>` becomes — with measure `m = fn.decreases`:

        ```antt
        f_rec : ℕ → T… → R
        f_rec zero p     = <body, each self-call ↦ dead const of sort R>
        f_rec (suc k) p  = <body, each self-call ↦ f_rec k args'>

        f : T… → R
        f p = f_rec (up m) p

        f_rec_spec : (k : ℕ) → (p : T)… → (up m ≤ₙ k → req… → ens[f_rec k p/result])
        f_size_i   : (p : T)… → (req…) → (pathcond…) → (m'_i < m)   -- per site
        f_spec     : (p : T)… → (req…) → ens                         -- public contract
        ```

        Running the body (with dead calls) at `zero` is what makes fuel
        `up m` sufficient: `f_rec (up m)` allows `up m` nested calls plus
        one top-level evaluation, exactly matching a chain that decreases
        `m` by ≥ 1 per call. Each `f_rec_spec` IH carries the `up m' ≤ₙ k`
        premise so dead base-clause calls can't fire it.
        """
        assert self.ctx is not None
        m = fn.decreases
        assert m is not None and m.sort is Sort.INT
        ctx = self.ctx
        ctx.fn_name = antt_name
        ctx.param_names = param_names
        ctx.result_args = " ".join(param_names.values())
        ctx.self_pyname = fn.name
        ctx.worker_name = worker_name
        ctx.fuel_name = ""

        lines: list[str] = []
        if fn.loc:
            lines.append(
                f"-- {fn.module}.py:{fn.loc.line} `{fn.name}` "
                f"(recursive, decreases {fn.decreases.kind})"
            )
        binders = " ".join(param_names[p.name] for p in fn.params)
        dead = _deadify(fn.body, fn.name, fn.return_ty)
        sites = _self_call_paths(fn.body, fn.name)
        ctx.use("ℕ")
        ctx.use("zero")
        ctx.use("suc")

        # worker: `f_rec zero p` evaluates the body with dead self-calls;
        # `f_rec (suc k) p` recurs with `f_rec k` at each site.
        ctx.fn_name = worker_name
        sig_tys = ["ℕ", *(self._ty(p.ty) for p in fn.params), self._ty(fn.return_ty)]
        lines.append(f"{worker_name} : {' → '.join(sig_tys)}")
        lines.append(f"{worker_name} zero {binders} = {self.render(dead)}".rstrip())
        ctx.fuel_name = fuel_name
        lines.append(
            f"{worker_name} (suc {fuel_name}) {binders} = {self.render(fn.body)}".rstrip()
        )
        lines.append("")

        # wrapper: `f p = f_rec (up m) p`
        ctx.fn_name = antt_name
        ctx.fuel_name = ""
        lines.append(f"{antt_name} : {' → '.join(sig_tys[1:])}")
        fuel_arg = Expr("tonat", Sort.NAT, children=(m,))
        arg_exprs = (fuel_arg, *(Expr.var(p.name, p.ty) for p in fn.params))
        lines.append(
            f"{antt_name} {binders} = {worker_name} {self._app_args(arg_exprs)}".rstrip()
        )
        lines.append("")

        # worker spec: clause-style recursive proof. `result` renders as
        # `f_rec <fuel> <params>` while `ctx.fuel_name` is set.
        ctx.fn_name = worker_name
        ctx.fuel_name = fuel_name
        ctx.use("◌≤ₙ◌")
        fuel_prem = f"({self.render(Expr('tonat', Sort.NAT, children=(m,)))} ≤ₙ {fuel_name})"
        spec_goal = " → ".join(
            [fuel_prem, *(f"({self.render(r)})" for r in fn.requires), f"({self._ensures_goal(fn)})"]
        )
        telescope = [
            f"({fuel_name} : ℕ)",
            *(f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params),
        ]
        lines.append(f"{worker_spec_name} : {' → '.join(telescope)} → {spec_goal}")
        unfold_names = [worker_name]
        for h in fn.loops:
            unfold_names.append(ctx.loop_names[h.id])
        if any(
            _expr_has_kind(t, "isnone")
            for t in (fn.body, *fn.requires, *fn.ensures)
        ):
            unfold_names.append("Option-elim")
            ctx.use("Option-elim")
        unfold_names.extend(self._spec_unfolds(fn))
        lines.append(f"unfolding {' '.join(unfold_names)}")
        taken = set(param_names.values()) | {fuel_name} | set(ctx.antt_names.values())
        zero_proof = self._worker_proof(
            fn, dead, worker_spec_name, fuel_name, taken, f"{worker_spec_name}_base"
        )
        lines.append(f"{worker_spec_name} zero {binders} = {zero_proof}".rstrip())
        suc_proof = self._worker_proof(
            fn, fn.body, worker_spec_name, fuel_name, taken, f"{worker_spec_name}_step"
        )
        lines.append(
            f"{worker_spec_name} (suc {fuel_name}) {binders} = {suc_proof}".rstrip()
        )
        lines.append("")

        # public spec: the caller-facing contract, discharged by applying
        # the worker spec at the actual fuel `up m` — `f_rec` stays opaque.
        ctx.fn_name = antt_name
        ctx.fuel_name = ""
        telescope = [f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params]
        for r in fn.requires:
            telescope.append(f"({self.render(r)})")
        lines.append(f"{spec_name} : {' → '.join([*telescope, self._ensures_goal(fn)])}")
        pub_unfolds = [antt_name, *self._spec_unfolds(fn)]
        lines.append(f"unfolding {' '.join(pub_unfolds)}")
        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(ctx.antt_names.values())
        for _ in fn.requires:
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        if ctx.holes:
            lines.append(f"{spec_name} {' '.join(clause_args)} = ?{spec_name}".rstrip())
        else:
            up_m = self.render(Expr("tonat", Sort.NAT, children=(m,)))
            apply = f"{worker_spec_name} ({up_m}) {binders}".rstrip()
            trees = [m, *fn.requires, *fn.ensures, fn.body]
            sets = self._arith_args(trees, [m], [m]) + [apply]
            lst = f"({', '.join(sets)})"
            lines.append(
                f"{spec_name} {' '.join(clause_args)} = "
                f"first_of (omega {lst}, grind {lst})".rstrip()
            )
        lines.append("")

        # size obligations — after `f`/`f_spec` since instantiated measures
        # and path conditions may mention self-calls, rendered via the
        # public `f`.
        for i, (site, path) in enumerate(sites):
            lines.append(self._size_decl(fn, size_names[i], site, path, param_names))
        return "\n".join(lines)

    def _size_decl(
        self,
        fn: Function,
        size_name: str,
        site: Expr,
        path: tuple[tuple[Expr, bool], ...],
        param_names: dict[str, str],
    ) -> str:
        """One `f_size` decl: under `requires` and the `ite` path
        conditions leading to `site`, the measure at the call arguments
        is strictly below the measure at the parameters (`m' < m`)."""
        assert self.ctx is not None
        m = fn.decreases
        assert m is not None
        pmap = {p.name: a for p, a in zip(fn.params, site.children)}
        m_inst = _subst_contract(m, pmap, site)
        goal = Expr("cmp", Sort.PROP, value="<", children=(m_inst, m))
        props = [_bool_prop(c, pol) for c, pol in path]

        lines: list[str] = []
        loc = f" at {fn.module}.py:{site.loc.line}" if site.loc else ""
        lines.append(f"-- decreases check: recursive call{loc}")
        telescope = [f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params]
        for r in fn.requires:
            telescope.append(f"({self.render(r)})")
        for prop in props:
            telescope.append(f"({self.render(prop)})")
        lines.append(f"{size_name} : {' → '.join(telescope)} → {self.render(goal)}")
        size_unfolds = _ext_decls(*fn.requires)
        if size_unfolds:
            lines.append(f"unfolding {' '.join(size_unfolds)}")
        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(self.ctx.antt_names.values())
        for _ in range(len(fn.requires) + len(path)):
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        if self.ctx.holes:
            lines.append(f"{size_name} {' '.join(clause_args)} = ?{size_name}".rstrip())
        else:
            sets = self._arith_args(
                [m_inst, m, *props, *fn.requires], [], [m_inst, m]
            )
            lst = f"({', '.join(sets)})"
            lines.append(
                f"{size_name} {' '.join(clause_args)} = "
                f"first_of (omega {lst}, grind {lst})".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def _assert_decl(
        self,
        fn: Function,
        name: str,
        cond: Expr,
        path: tuple[tuple[Expr, bool], ...],
        param_names: dict[str, str],
    ) -> str:
        """One `f_assert_i` decl: under `requires` and the `ite` path
        conditions leading to the `assert`, its Bool condition holds —
        the runtime check is a proof obligation here (Python-faithful:
        a program that passes all asserts is the only one the ensures
        talks about).
        """
        ctx = self.ctx
        assert ctx is not None
        ctx.fn_name = name
        ctx.param_names = param_names
        ctx.result_args = " ".join(param_names.values())
        ctx.self_pyname = ""
        ctx.fuel_name = ""
        goal = _bool_prop(cond, True)
        props = [_bool_prop(c, pol) for c, pol in path]

        lines: list[str] = []
        loc = f" at {fn.module}.py:{cond.loc.line}" if cond.loc else ""
        lines.append(f"-- assertion{loc}")
        telescope = [
            f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params
        ]
        for r in fn.requires:
            telescope.append(f"({self.render(r)})")
        for prop in props:
            telescope.append(f"({self.render(prop)})")
        lines.append(f"{name} : {' → '.join(telescope)} → {self.render(goal)}")

        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(ctx.antt_names.values())
        # the condition and the path tests may call contracted functions —
        # instantiate their contracts as tactic entries / en-lets so the
        # obligation discharges against callee specs (self-calls included:
        # they instantiate the public spec, like `f_size` decls do).
        instantiated: list[tuple[Function, Expr, list[Expr], list[Expr]]] = []
        loop_lets: list[str] = []
        loop_goal_exprs: list[Expr] = []
        for t in (cond, *(c for c, _ in path)):
            inst, llets, lgexprs = self._collect_sites(t, None, taken)
            instantiated += inst
            loop_lets += llets
            loop_goal_exprs += lgexprs
        unfolds = _ext_decls(
            *fn.requires,
            *(r for _, _, reqs, ens in instantiated for r in (*reqs, *ens)),
        )
        if unfolds:
            lines.append(f"unfolding {' '.join(unfolds)}")
        for _ in range(len(fn.requires) + len(path)):
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        if ctx.holes:
            lines.append(f"{name} {' '.join(clause_args)} = ?{name}".rstrip())
        else:
            entries = [
                f"{ctx.spec_names[callee.name]} "
                f"{self._app_args(site.children)}".rstrip()
                for callee, site, _, _ in instantiated
            ]
            trees = [goal, *props, *fn.requires] + loop_goal_exprs
            for _, _, reqs, ens in instantiated:
                trees += reqs + ens
            sets = self._arith_args(trees, [], [goal, *props]) + entries
            lst = f"({', '.join(sets)})"
            final = f"first_of (omega {lst}, grind {lst})"
            lines.append(
                f"{name} {' '.join(clause_args)} = "
                f"{' '.join([*loop_lets, final])}".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def _worker_proof(
        self,
        fn: Function,
        clause_body: Expr,
        worker_spec_name: str,
        fuel_name: str,
        taken: set[str],
        hole: str,
    ) -> str:
        """Proof term for one `f_rec_spec` clause: one IH entry
        `f_rec_spec <fuel> <args'>` per self-call site and one unapplied
        `callee_spec <args'>` entry per other call site — both are
        implication-shaped hypotheses the goal's tactics fire under the
        in-goal requires/fuel premises (unlike `render_function`'s spec,
        a clause proof can't `let rq` — the function's requires aren't
        binders here). Loop-helper en-lets are unconditional equations and
        stay lets. The `zero` clause's body is deadified — no self-sites."""
        assert self.ctx is not None
        m = fn.decreases
        assert m is not None
        self.ctx.fuel_name = fuel_name
        self_sites = [s for s, _ in _self_call_paths(clause_body, fn.name)]
        ihs = [
            f"{worker_spec_name} {fuel_name} {self._app_args(s.children)}".rstrip()
            for s in self_sites
        ]
        measures = [m]
        for s in self_sites:
            pmap = {p.name: a for p, a in zip(fn.params, s.children)}
            measures.append(_subst_contract(m, pmap, s))
        instantiated, loop_lets, loop_goal_exprs = self._collect_sites(
            clause_body, fn.name, taken
        )
        entries = [
            f"{self.ctx.spec_names[callee.name]} "
            f"{self._app_args(site.children)}".rstrip()
            for callee, site, _, _ in instantiated
        ]
        trees = [clause_body, *fn.requires, *fn.ensures, *measures] + loop_goal_exprs
        for _, _, reqs, ens in instantiated:
            trees += reqs + ens
        sets = self._arith_args(trees, measures) + ihs + entries
        if self.ctx.holes:
            return f"?{hole}"
        lst = f"({', '.join(sets)})"
        final = f"first_of (omega {lst}, grind {lst})"
        return " ".join([*loop_lets, final])

    def _arith_args(
        self,
        trees: list[Expr],
        up_atoms: list[Expr],
        mod_trees: list[Expr] | None = None,
    ) -> list[str]:
        """Tactic list entries for arithmetic goals: `linear` [+
        `division`], [`mod-lt-abs`/`mod_nonneg`/`abs_of_nonneg` per `a % b`
        in `mod_trees` (default `up_atoms`)], [`one_part q` per `up q`
        atom], [`lengths`/`elements` when list ops appear], plus the
        module's @pa.lemma proof decls (always-on ruleset entries)."""
        trees = trees + self._spec_bodies(trees)
        sets = ["linear"]
        sets += self._lemma_entries()
        self.ctx.use("linear")  # type: ignore[union-attr]
        if any(self._uses_divmod(t) for t in trees):
            sets.append("division")
            self.ctx.use("division")  # type: ignore[union-attr]
        rs: set[str] = set()
        for t in trees:
            _list_rulesets(t, rs)
        for name in sorted(rs):
            self.ctx.use(name)  # type: ignore[union-attr]
            sets.append(name)
        atoms: list[Expr] = []
        for t in (up_atoms if mod_trees is None else mod_trees):
            _mod_atoms(t, atoms)
        if atoms:
            self.ctx.use("mod-lt-abs")  # type: ignore[union-attr]
            self.ctx.use("mod_nonneg")  # type: ignore[union-attr]
            self.ctx.use("abs_of_nonneg")  # type: ignore[union-attr]
        for a in dict.fromkeys(atoms):
            sets.append(f"mod-lt-abs ({self.render(a)})")
            sets.append(f"mod_nonneg ({self.render(a)})")
        if atoms:
            sets.append("abs_of_nonneg")
        one_parts = list(up_atoms)
        for t in trees:
            _tonat_sources(t, one_parts)
        for q in dict.fromkeys(one_parts):
            self.ctx.use("one_part")  # type: ignore[union-attr]
            sets.append(f"one_part ({self.render(q)})")
        return sets

    def _ensures_goal(self, fn: Function) -> str:
        """Ensures clauses conjoined with `×`; empty -> `Unit {0}`."""
        if not fn.ensures:
            return "Unit {0}"
        parts = [f"({self.render(e)})" for e in fn.ensures]
        return " × ".join(parts)

    def _hyp_name(self, taken: set[str]) -> str:
        if "h" not in taken:
            return "h"
        i = 1
        while f"h{i}" in taken:
            i += 1
        return f"h{i}"

    def _proof(self, fn: Function, spec_name: str, taken: set[str]) -> str:
        """Proof term: `tt` for empty ensures, else `first_of (omega, grind)`.

        `omega` is the fast path for linear arithmetic; `grind` adds case
        splits (needed for `cond`/if bodies and Bool tests). Both share the
        `linear` ruleset for ℤ, plus `division` when `/` or `%` appear.

        When the body calls contracted functions the proof is a let-script:
        for each call site (post-order — inner calls first), the callee's
        `requires` instantiated at the call arguments are discharged as `rq`
        subgoals, then `callee_spec args rq…` yields the instantiated
        `ensures` as an `en` hypothesis. Let-bound facts are in scope for
        later tactics, so the final cascade needs no explicit arguments —
        and a callee `requires` that does not follow is rejected loudly.

        In holes mode the proof is a named hole `?<spec>` admitted by
        signature under `antt check --allow-holes`; the cascade's imports
        are still recorded so a hand-filled proof can use them.
        """
        instantiated, loop_lets, loop_goal_exprs = self._collect_sites(
            fn.body, None, taken
        )
        trivial = not fn.ensures or all(
            e.kind == "pconst" and e.value for e in fn.ensures
        )
        if trivial and not instantiated and not loop_lets and fn.tactics is None:
            # goal is `Unit` / `Unit {0}` — `tt` proves it
            return f"?{spec_name}" if self.ctx.holes else "tt"  # type: ignore[union-attr]
        sets = ["linear"]
        sets += self._lemma_entries()
        trees = list(fn.ensures) + [fn.body] + list(fn.requires) + loop_goal_exprs
        for _, _, reqs, ens in instantiated:
            trees += reqs + ens
        trees += self._spec_bodies(trees)
        if self.ctx.holes:  # type: ignore[union-attr]
            if any(self._uses_divmod(t) for t in trees):
                self.ctx.use("division")  # type: ignore[union-attr]
            self.ctx.use("linear")  # type: ignore[union-attr]
            return f"?{spec_name}"
        if trivial:
            # `tt` proves a Unit goal — the en-lets still carry facts but
            # no tactic list is emitted, so no imports are recorded.
            final = "tt"
        elif fn.tactics is not None:
            # `tactics=` on @pa.contract: the verbatim `first_of` argument
            # list replaces the default cascade.
            self._register_tactic_imports(fn.tactics)
            final = f"first_of ({fn.tactics})"
        else:
            if any(self._uses_divmod(t) for t in trees):
                sets.append("division")
                self.ctx.use("division")  # type: ignore[union-attr]
            self.ctx.use("linear")  # type: ignore[union-attr]
            rs: set[str] = set()
            for t in trees:
                _list_rulesets(t, rs)
            for name in sorted(rs):
                self.ctx.use(name)  # type: ignore[union-attr]
                sets.append(name)
            # `up`-wrapped fuel sources need `one_part` (the ℤ→ℕ parts
            # lemma) in the tactic list for omega/grind to case-split.
            one_parts: list[Expr] = []
            for t in trees:
                _tonat_sources(t, one_parts)
            for q in dict.fromkeys(one_parts):
                self.ctx.use("one_part")  # type: ignore[union-attr]
                sets.append(f"one_part ({self.render(q)})")
            lst = f"({', '.join(sets)})"
            final = f"first_of (omega {lst}, grind {lst})"
        if not instantiated and not loop_lets:
            return final
        return " ".join(
            [*self._callee_lets(instantiated, taken), *loop_lets, final]
        )

    def _collect_sites(
        self, body: Expr, skip_value: str | None, taken: set[str]
    ) -> tuple[
        list[tuple[Function, Expr, list[Expr], list[Expr]]],
        list[str],
        list[Expr],
    ]:
        """Instantiate callee contracts at `call` sites (post-order) and
        build `en` lets for `loopcall` sites. A site whose `value` is
        `skip_value` — a self-call being re-encoded as an IH entry by the
        recursion worker — is excluded. Returns (instantiated sites, loop
        en-let lines, loop goal exprs for the ruleset scan)."""
        instantiated: list[tuple[Function, Expr, list[Expr], list[Expr]]] = []
        for site in _call_sites(body):
            if site.value == skip_value:
                continue
            callee = self.ctx.module_fns[str(site.value)]  # type: ignore[union-attr]
            pmap = {p.name: a for p, a in zip(callee.params, site.children)}
            instantiated.append(
                (
                    callee,
                    site,
                    [_subst_contract(r, pmap, site) for r in callee.requires],
                    [_subst_contract(e, pmap, site) for e in callee.ensures],
                )
            )

        # Loop helpers: for each `loopcall` site an `en` let instantiates
        # the helper's invariant at the actual args:
        #   let en : (L fuel args).j ≡ acc_j + of_nat fuel · d_j [× …]
        #         = L_spec fuel args in        (range)
        #   let en : (L xs args).j ≡ acc_j ⊕ Ψ_j [× …]
        #         = L_spec xs args in          (list)
        # Callees inside instantiated Ψs get their own rq/en lets too.
        def instantiate_calls_in(psi: Expr) -> None:
            for cs in _call_sites(psi):
                if cs.value == skip_value:
                    continue
                callee = self.ctx.module_fns[str(cs.value)]  # type: ignore[union-attr]
                cpmap = {p.name: a for p, a in zip(callee.params, cs.children)}
                instantiated.append(
                    (
                        callee,
                        cs,
                        [_subst_contract(r, cpmap, cs) for r in callee.requires],
                        [_subst_contract(e, cpmap, cs) for e in callee.ensures],
                    )
                )

        loop_lets: list[str] = []
        loop_goal_exprs: list[Expr] = []
        for site, site_path in _loop_sites_with_paths(body):
            h = self.ctx.loop_helpers[str(site.value)]  # type: ignore[union-attr]
            if isinstance(h, WhileLoopHelper):
                # A `while` site yields the entry invariant `rq`, the
                # fuel premise `rqm` (`up m₀ ≤ₙ up m₀`) and the exit fact
                # `en` (invariant ∧ ¬cond at the result state). Under an
                # `ite` path the facts take implication shape `P → …`:
                # the loop only ran under that polarity, and the proof is
                # unconditional (an implication needn't hold to be let).
                ncap = len(h.caps)
                arg_map = {
                    c: site.children[1 + i]
                    for i, (c, _) in enumerate(h.caps)
                }
                arg_map.update(
                    {
                        a: site.children[1 + ncap + j]
                        for j, (a, _) in enumerate(h.accs)
                    }
                )
                i0 = _subst_contract(h.invariant, arg_map, site)
                m0 = _subst_contract(h.measure, arg_map, site)
                post_map = dict(arg_map)
                post_map.update(
                    {
                        a: (site if len(h.accs) == 1 else Expr.proj(site, j, loc=site.loc))
                        for j, (a, _) in enumerate(h.accs)
                    }
                )
                post = Expr(
                    "all", Sort.PROP,
                    children=(
                        _subst_contract(h.invariant, post_map, site),
                        _subst_contract(_bool_prop(h.cond, False), post_map, site),
                    ),
                )
                for t in (i0, m0, post):
                    instantiate_calls_in(t)
                path_props = [_bool_prop(c, pol) for c, pol in site_path]
                self.ctx.use("up")  # type: ignore[union-attr]
                self.ctx.use("◌≤ₙ◌")  # type: ignore[union-attr]
                sets = self._arith_args(
                    [i0, m0, post, *path_props], [m0]
                )
                rlst = f"({', '.join(sets)})"
                rq = _fresh("rq", taken)
                rq_ty = " → ".join(
                    [*(f"({self.render(p)})" for p in path_props),
                     f"({self.render(i0)})"]
                )
                loop_lets.append(
                    f"let {rq} : {rq_ty} = "
                    f"first_of (omega {rlst}, grind {rlst}) in"
                )
                rqm = _fresh("rq", taken)
                m0s = self.render(m0)
                loop_lets.append(
                    f"let {rqm} : (up ({m0s}) ≤ₙ up ({m0s})) = "
                    f"first_of (omega {rlst}, grind {rlst}) in"
                )
                en = _fresh("en", taken)
                post_s = self.render(post)
                app = (
                    f"{self.ctx.loop_spec_names[h.id]} "  # type: ignore[union-attr]
                    f"{self._app_args(site.children)}"
                ).rstrip()
                if not path_props:
                    loop_lets.append(
                        f"let {en} : ({post_s}) = {app} {rqm} {rq} in"
                    )
                else:
                    en_ty = " → ".join(
                        [*(f"({self.render(p)})" for p in path_props),
                         f"({post_s})"]
                    )
                    elst = f"({', '.join([*sets, app, rqm, rq])})"
                    loop_lets.append(
                        f"let {en} : {en_ty} = "
                        f"first_of (omega {elst}, grind {elst}) in"
                    )
                loop_goal_exprs += [i0, post]
                continue
            ncap = len(h.caps)
            if isinstance(h, LoopHelper):
                pmap = {LOOP_FUEL: site.children[0]}
                psis = [_loop_psi(a, d) for a, d in zip(h.accs, h.deltas)]
            else:
                pmap = {LOOP_SRC: site.children[0]}
                psis = [_list_psi(h, j) for j in range(len(h.accs))]
            pmap.update(
                {LOOP_CAP + c: a for (c, _), a in zip(h.caps, site.children[1:1 + ncap])}
            )
            pmap.update(
                {LOOP_ACC + a: e for a, e in zip(h.accs, site.children[1 + ncap:])}
            )
            en_exprs: list[Expr] = []
            for j, psi_t in enumerate(psis):
                lhs = (
                    site
                    if len(h.accs) == 1
                    else Expr.proj(site, j)
                )
                psi = _subst_contract(psi_t, pmap, site)
                en_exprs.append(
                    Expr("cmp", Sort.PROP, value="==", children=(lhs, psi))
                )
                instantiate_calls_in(psi)
            loop_goal_exprs.extend(en_exprs)
            en_type = (
                en_exprs[0]
                if len(en_exprs) == 1
                else Expr("all", Sort.PROP, children=tuple(en_exprs))
            )
            en = _fresh("en", taken)
            app = f"{self.ctx.loop_spec_names[h.id]} {self._app_args(site.children)}"  # type: ignore[union-attr]
            loop_lets.append(f"let {en} : ({self.render(en_type)}) = {app} in")
        return instantiated, loop_lets, loop_goal_exprs

    def _callee_lets(
        self,
        instantiated: list[tuple[Function, Expr, list[Expr], list[Expr]]],
        taken: set[str],
    ) -> list[str]:
        """`let rq/en` lines for instantiated callee contracts."""
        lets: list[str] = []
        for callee, site, reqs, ens in instantiated:
            rq_names: list[str] = []
            for r in reqs:
                rq = _fresh("rq", taken)
                inner = "linear"
                if self._uses_divmod(r) or any(
                    self._uses_divmod(b) for b in self._spec_bodies([r])
                ):
                    inner += ", division"
                    self.ctx.use("division")  # type: ignore[union-attr]
                self.ctx.use("linear")  # type: ignore[union-attr]
                entries = self._lemma_entries()
                if entries:
                    inner += ", " + ", ".join(entries)
                rlst = f"({inner})"
                lets.append(
                    f"let {rq} : ({self.render(r)}) = "
                    f"first_of (omega {rlst}, grind {rlst}) in"
                )
                rq_names.append(rq)
            if ens:
                en = _fresh("en", taken)
                goal = " × ".join(f"({self.render(e)})" for e in ens)
                app = self.ctx.spec_names[callee.name]  # type: ignore[union-attr]
                if site.children:
                    app += f" {self._app_args(site.children)}"
                if rq_names:
                    app += " " + " ".join(rq_names)
                lets.append(f"let {en} : ({goal}) = {app} in")
        return lets

    @staticmethod
    def _uses_divmod(e: Expr) -> bool:
        if e.kind == "binop" and e.value in ("//", "%"):
            return True
        return any(_Renderer._uses_divmod(c) for c in e.children)


def _call_sites(body: Expr) -> list[Expr]:
    """`call` nodes in post-order — a call's argument calls come first, so
    their facts are let-bound before the outer site needs them."""
    out: list[Expr] = []
    seen: set[Expr] = set()

    def walk(e: Expr) -> None:
        for c in e.children:
            walk(c)
        if e.kind == "call" and e not in seen:
            seen.add(e)
            out.append(e)

    walk(body)
    return out


def _scalar_ty(sort: Sort) -> Ty:
    ty = ty_of_sort(sort)
    assert ty is not None, f"non-scalar sort {sort}"
    return ty


def _deadify(e: Expr, self_name: str, ret_ty: Ty) -> Expr:
    """Replace self-`call` nodes with dead constants — the body of the
    `f_rec zero` clause, where no fuel remains for a nested call."""
    if e.kind == "call" and e.value == self_name:
        return dead_expr(ret_ty)
    if e.children:
        children = tuple(_deadify(c, self_name, ret_ty) for c in e.children)
        if e.kind == "proj" and children[0].kind == "tuple":
            # proj on the fresh dead literal — collapse like the frontend does
            return children[0].children[int(e.value)]
        return dataclasses.replace(e, children=children)
    return e


def _self_call_paths(
    body: Expr, self_name: str
) -> list[tuple[Expr, tuple[tuple[Expr, bool], ...]]]:
    """Self-`call` nodes in post-order, each with the `ite` path
    conditions enclosing it — `(Bool test, taken polarity)` pairs. A call
    inside a test sits at the enclosing path level."""
    out: list[tuple[Expr, tuple[tuple[Expr, bool], ...]]] = []

    def walk(e: Expr, path: tuple[tuple[Expr, bool], ...]) -> None:
        if e.kind == "ite":
            c, t, el = e.children
            walk(c, path)
            walk(t, (*path, (c, True)))
            walk(el, (*path, (c, False)))
            return
        for ch in e.children:
            walk(ch, path)
        if e.kind == "call" and e.value == self_name:
            out.append((e, path))

    walk(body, ())
    # `a, b = f(…)` duplicates the call node — one obligation per *distinct*
    # site (structural equality keeps same-located duplicates out).
    return list(dict.fromkeys(out))


def _bool_prop(e: Expr, pol: bool) -> Expr:
    """A Bool test as a proposition (`pol`=True) or its negation — the
    path-condition binders of `f_size` decls."""
    if e.kind == "not":
        return _bool_prop(e.children[0], not pol)
    if e.kind == "binop" and e.value in ("&&", "||"):
        # && true → a × b;  || true → a ⊎ b;  && false → ¬a ⊎ ¬b;  || false → ¬a × ¬b
        kind = "pand" if (e.value == "&&") == pol else "por"
        return Expr(
            kind, Sort.PROP,
            children=tuple(_bool_prop(c, pol) for c in e.children),
        )
    if e.kind == "cmp" and e.sort is Sort.BOOL:
        op = str(e.value)
        if e.children[0].sort is Sort.INT:
            # int comparisons translate to prop-level comparisons
            if not pol:
                op = {"<": ">=", "<=": ">", ">": "<=", ">=": "<",
                      "==": "!=", "!=": "=="}[op]
            return Expr("cmp", Sort.PROP, value=op, children=e.children)
        # other Bool tests (float/bool cmp, calls, vars): `e ≡ true/false`
        return Expr(
            "cmp", Sort.PROP, value="==",
            children=(e, Expr.const(pol)),
        )
    if e.kind == "isnone":
        x = e.children[0]
        op = "==" if (e.value == "is_none") == pol else "!="
        return Expr("cmp", Sort.PROP, value=op, children=(x, Expr.none(x.ty)))
    if e.kind == "const" and e.sort is Sort.BOOL:
        return Expr("pconst", Sort.PROP, value=bool(e.value) == pol)
    return Expr(
        "cmp", Sort.PROP, value="==",
        children=(e, Expr.const(pol)),
    )


def _mod_atoms(e: Expr, out: list[Expr]) -> None:
    """Collect the dividend of every `a % b` binop — each needs
    `mod-lt-abs`/`mod_nonneg`/`abs_of_nonneg` tactic entries."""
    if e.kind == "binop" and e.value == "%":
        out.append(e.children[0])
    for c in e.children:
        _mod_atoms(c, out)


def _expr_has_kind(e: Expr, kind: str) -> bool:
    return e.kind == kind or any(_expr_has_kind(c, kind) for c in e.children)


def _loop_sites_with_paths(body: Expr) -> list[tuple[Expr, tuple[tuple[Expr, bool], ...]]]:
    """`loopcall` nodes in post-order, each with its `ite` path —
    `(cond, polarity)` pairs like `_self_call_paths`. A `while` site
    under a branch only produces its facts under that polarity."""
    out: list[tuple[Expr, tuple[tuple[Expr, bool], ...]]] = []
    seen: set[Expr] = set()

    def walk(e: Expr, path: tuple[tuple[Expr, bool], ...]) -> None:
        if e.kind == "ite":
            c, t, el = e.children
            walk(c, path)
            walk(t, (*path, (c, True)))
            walk(el, (*path, (c, False)))
            return
        for ch in e.children:
            walk(ch, path)
        if e.kind == "loopcall" and e not in seen:
            seen.add(e)
            out.append((e, path))

    walk(body, ())
    return out


def _loop_psi(acc_name: str, delta: Expr) -> Expr:
    """`acc + of_nat fuel * delta` — the helper invariant's per-acc RHS."""
    return Expr(
        "binop", Sort.INT, value="+",
        children=(
            Expr("var", Sort.INT, value=LOOP_ACC + acc_name),
            Expr(
                "binop", Sort.INT, value="*",
                children=(
                    Expr(
                        "ofnat", Sort.INT,
                        children=(Expr("var", Sort.NAT, value=LOOP_FUEL),),
                    ),
                    delta,
                ),
            ),
        ),
    )


def _list_rulesets(e: Expr, out: set[str]) -> None:
    """native.List rulesets a goal may need as tactic entries — `lengths`
    rewrites `length`/`take`/append combinations, `elements` covers
    `get_or`/`get_elem?` indexing facts."""
    if e.kind in ("append", "len", "take"):
        out.add("lengths")
    if e.kind in ("getelem", "getor", "shadowcall"):
        out.add("elements")
        out.add("lengths")
    for c in e.children:
        _list_rulesets(c, out)


def _list_psi(h: ListLoopHelper, j: int) -> Expr:
    """Per-acc invariant RHS `a_j ⊕ Ψ` for a `for x in xs` helper —
    `a ± of_nat (length src) · d` (element-free int delta),
    `a ± E_j src c…` (element-dependent int delta), `a ++ src` for a
    `[x]`-singleton delta (its shadow is the identity), `a ++ E_j src c…`
    otherwise."""
    ty = h.acc_tys[j]
    acc = Expr("var", ty.sort, value=LOOP_ACC + h.accs[j], ty=ty)
    src = Expr("var", Sort.LIST, value=LOOP_SRC, ty=Ty.list(h.elem_ty))
    op, d, shadow = h.acc_ops[j], h.deltas[j], h.shadows[j]
    if shadow is not None:
        e_app = Expr(
            "shadowcall", ty.sort, value=(h.id, j),
            children=(
                src,
                *(Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps),
            ),
            ty=ty,
        )
        if op == "++":
            return Expr("append", Sort.LIST, children=(acc, e_app), ty=ty)
        return Expr("binop", Sort.INT, value=op, children=(acc, e_app), ty=ty)
    if op == "++":
        return Expr("append", Sort.LIST, children=(acc, src), ty=ty)
    coef = Expr(
        "binop", Sort.INT, value="*",
        children=(Expr("len", Sort.INT, children=(src,), ty=Ty.INT), d),
        ty=Ty.INT,
    )
    return Expr("binop", Sort.INT, value=op, children=(acc, coef), ty=ty)


def _tonat_sources(e: Expr, out: list[Expr]) -> None:
    """Collect the ℤ exprs wrapped by `tonat` (they need `one_part` args)."""
    if e.kind == "tonat":
        out.append(e.children[0])
    for c in e.children:
        _tonat_sources(c, out)


def _subst_contract(e: Expr, param_map: dict[str, Expr], call_node: Expr) -> Expr:
    """Instantiate a callee contract clause at a call site.

    `var` nodes naming callee params become the argument Exprs; `result`
    becomes the call node itself (it denotes `g args`). `old` substitutes
    inside — the backend renders `old` as its child anyway.
    """
    if e.kind == "var":
        return param_map.get(str(e.value), e)
    if e.kind == "result":
        return call_node
    if e.children:
        return dataclasses.replace(
            e,
            children=tuple(_subst_contract(c, param_map, call_node) for c in e.children),
        )
    return e


def _fresh(base: str, taken: set[str]) -> str:
    i = 1
    while f"{base}{i}" in taken:
        i += 1
    name = f"{base}{i}"
    taken.add(name)
    return name


def _topo_sort(fns: list[Function]) -> list[Function]:
    """Order functions so every callee precedes its callers — AnTT names
    see only what stands above them. Call cycles were already rejected."""
    by_name = {f.name: f for f in fns}
    done: set[str] = set()
    out: list[Function] = []

    def emit(f: Function) -> None:
        if f.name in done:
            return
        done.add(f.name)
        for callee in f.calls:
            g = by_name.get(callee)
            if g is not None:
                emit(g)
        out.append(f)

    for f in fns:
        emit(f)
    return out


def _expr_uses_float(e: Expr) -> bool:
    if e.sort is Sort.FLOAT:
        return True
    return any(_expr_uses_float(c) for c in e.children)


def _project_uses_float(decls: list["Function | SpecDecl"]) -> bool:
    for d in decls:
        if isinstance(d, SpecDecl):
            if any(p.ty == Ty.FLOAT for p in d.params) or _expr_uses_float(d.body):
                return True
            continue
        fn = d
        if fn.return_ty == Ty.FLOAT or any(p.ty == Ty.FLOAT for p in fn.params):
            return True
        trees = [fn.body, *fn.requires, *fn.ensures]
        for h in fn.loops:
            if isinstance(h, WhileLoopHelper):
                trees += [h.cond, *h.steps, h.invariant, h.measure]
            else:
                trees += h.deltas
            if any(t is Ty.FLOAT for _, t in h.caps):
                return True
        if any(_expr_uses_float(t) for t in trees):
            return True
    return False


def _ext_decls(*trees: Expr) -> list[str]:
    """Sorted unique `pa.antt` decl names in the trees — the `unfolding`
    entries a spec needs for tactics to see through the external
    declarations it mentions (they must be `unfoldable pub`)."""
    names: set[str] = set()

    def walk(e: Expr) -> None:
        if e.kind == "anttref":
            ref = e.value
            assert isinstance(ref, AnttRef)
            names.add(ref.decl)
        for c in e.children:
            walk(c)

    for t in trees:
        walk(t)
    return sorted(names)


def _fn_antt_refs(fn: Function) -> list[AnttRef]:
    """Every `pa.antt` reference a function's IR mentions."""
    refs: list[AnttRef] = []

    def walk(e: Expr) -> None:
        if e.kind == "anttref":
            assert isinstance(e.value, AnttRef)
            refs.append(e.value)
        for c in e.children:
            walk(c)

    trees: list[Expr] = [fn.body, *fn.requires, *fn.ensures]
    if fn.decreases is not None:
        trees.append(fn.decreases)
    for h in fn.loops:
        if isinstance(h, WhileLoopHelper):
            trees.extend([h.cond, *h.steps, h.invariant, h.measure])
            continue
        trees.extend(h.deltas)
        if isinstance(h, LoopHelper):
            trees.extend([h.a, h.b, h.q])
        else:
            trees.append(h.source)
            trees.extend(s for s in h.shadows if s is not None)
    for t in trees:
        walk(t)
    return refs


def _decl_antt_refs(d: "Function | SpecDecl") -> list[AnttRef]:
    """Every `pa.antt` reference a decl's IR mentions — a spec/lemma's
    body, plus a lemma's external `proof=` declaration itself."""
    if not isinstance(d, SpecDecl):
        return _fn_antt_refs(d)
    refs: list[AnttRef] = []

    def walk(e: Expr) -> None:
        if e.kind == "anttref":
            assert isinstance(e.value, AnttRef)
            refs.append(e.value)
        for c in e.children:
            walk(c)

    walk(d.body)
    if d.proof is not None:
        refs.append(d.proof)
    return refs


def _resolve_antt_ref(path: Path) -> tuple[str, str, str]:
    """(project root, library name, qualified module) for a `pa.antt` file.

    The file must live under the `src/` of an AnTT library — the nearest
    ancestor `antt-project.json` governs it. Its own `pub mod` chain makes
    the file a module `<lib>.<dir…>.<stem>` (`src/Lib.antt` is the
    library's root module); only `pub` decls are reachable from outside.
    """
    if not path.is_file():
        raise PyanttError(f"`pa.antt` references {path}, which does not exist")
    proj = next(
        (c for c in path.parents if (c / "antt-project.json").is_file()),
        None,
    )
    if proj is None:
        raise PyanttError(
            f"`pa.antt` references {path}, which is not inside an AnTT "
            "library — no `antt-project.json` was found in its parent "
            "directories (the file must live under a library's `src/` and "
            "be named by a `pub mod` chain from its `Lib.antt`)"
        )
    cfg_path = proj / "antt-project.json"
    try:
        cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        raise PyanttError(f"cannot read {cfg_path}: {e}")
    name = cfg.get("name")
    if not isinstance(name, str) or not name:
        raise PyanttError(f"{cfg_path} has no `\"name\"` field")
    src_root = (proj / cfg.get("src", "src")).resolve()
    try:
        rel = path.resolve().relative_to(src_root)
    except ValueError:
        raise PyanttError(
            f"`pa.antt` references {path}, which is not under the "
            f"`{name}` library's source directory {src_root}"
        )
    parts = rel.with_suffix("").parts
    module = name if parts == ("Lib",) else ".".join((name, *parts))
    return str(proj), name, module


def _find_ieee(antt_home: str) -> Path:
    """Locate the vendored `RattleIeee` project.

    Bundled layout: `<home>/lib/ieee`. An antt checkout of the rattle
    monorepo keeps it at `<repo>/rattle/logic/semantics/ieee`.
    """
    home = Path(antt_home)
    for cand in (
        home / "lib" / "ieee",
        home.parent / "rattle" / "logic" / "semantics" / "ieee",
    ):
        if (cand / "antt-project.json").is_file():
            return cand
    raise PyanttError(
        "float support needs the RattleIeee library (IEEE-754 model), which is "
        "missing from this AnTT installation. The bundled copy lives at "
        "~/.local/share/pyantt/lib/ieee."
    )


def _topo_spec_decls(decls: list["SpecDecl"]) -> list["SpecDecl"]:
    """Order spec/lemma decls so applied abbrevs precede their users."""
    by_name = {d.name: d for d in decls}
    done: set[str] = set()
    out: list[SpecDecl] = []

    def emit(d: SpecDecl) -> None:
        if d.name in done:
            return
        done.add(d.name)
        for dep in d.deps:
            g = by_name.get(dep)
            if g is not None:
                emit(g)
        out.append(d)

    for d in decls:
        emit(d)
    return out


def render_project(
    decls: list["Function | SpecDecl"],
    antt_home: str,
    holes: bool = False,
) -> dict[str, str]:
    """Render all decls to {relative_path: text} for the AnTT project.

    With `holes`, every `*_spec` proof is `?<spec>` — checkable only under
    `antt check --allow-holes` or by hand-filling the holes.
    """
    by_module: dict[str, list] = {}
    for d in decls:
        by_module.setdefault(d.module, []).append(d)

    # `pa.antt` references: resolve each file's library once — the project
    # that governs it is mounted whole so its sibling imports resolve.
    ref_mods: dict[str, str] = {}  # resolved path -> qualified module
    ext_mounts: dict[str, str] = {}  # library name -> project root
    for d in decls:
        for ref in _decl_antt_refs(d):
            if ref.path in ref_mods:
                continue
            root, lib, module = _resolve_antt_ref(Path(ref.path))
            ref_mods[ref.path] = module
            prev = ext_mounts.get(lib)
            if prev is None:
                ext_mounts[lib] = root
            elif prev != root:
                raise PyanttError(
                    f"`pa.antt` references two libraries both named `{lib}` "
                    f"({prev} and {root})"
                )

    files: dict[str, str] = {}
    lib_mods: list[str] = []
    for module, mod_decls in sorted(by_module.items()):
        antt_mod = sanitize(module, set())
        lib_mods.append(antt_mod)
        renderer = _Renderer()
        spec_decls = _topo_spec_decls(
            [d for d in mod_decls if isinstance(d, SpecDecl)]
        )
        fns = _topo_sort([d for d in mod_decls if isinstance(d, Function)])
        module_fns = {fn.name: fn for fn in fns}
        spec_bodies = {d.name: d for d in spec_decls}
        used_names: set[str] = set()
        spec_abbrev_names = {
            d.name: sanitize(d.name, used_names) for d in spec_decls
        }
        lemma_proof_names = {
            d.name: sanitize(f"{spec_abbrev_names[d.name]}_proof", used_names)
            for d in spec_decls
            if d.kind == "lemma"
        }
        antt_names: dict[str, str] = {}
        for fn in fns:
            antt_names[fn.name] = sanitize(fn.name, used_names)
        spec_names = {
            fn.name: sanitize(f"{antt_names[fn.name]}_spec", used_names) for fn in fns
        }
        loop_helpers: dict[str, "LoopHelper | ListLoopHelper"] = {}
        loop_names: dict[str, str] = {}
        loop_spec_names: dict[str, str] = {}
        shadow_names: dict[tuple[str, int], str] = {}
        # recursion encoding: worker `f_rec`, its spec, and one `f_size_i`
        # decl per self-call site
        rec_names: dict[str, tuple[str, str, list[str]]] = {}
        for fn in fns:
            if not fn.recursive:
                continue
            worker = sanitize(f"{antt_names[fn.name]}_rec", used_names)
            worker_spec = sanitize(f"{worker}_spec", used_names)
            n_sites = len(_self_call_paths(fn.body, fn.name))
            sizes = [
                sanitize(f"{antt_names[fn.name]}_size_{i + 1}", used_names)
                for i in range(n_sites)
            ]
            rec_names[fn.name] = (worker, worker_spec, sizes)
        while_aux_names: dict[str, tuple[str, str]] = {}
        for fn in fns:
            for h in fn.loops:
                loop_helpers[h.id] = h
                if isinstance(h, WhileLoopHelper):
                    loop_names[h.id] = sanitize(
                        f"{antt_names[fn.name]}_{h.label}", used_names
                    )
                else:
                    loop_names[h.id] = sanitize(
                        f"{antt_names[fn.name]}_loop_{h.index}", used_names
                    )
                loop_spec_names[h.id] = sanitize(
                    f"{loop_names[h.id]}_spec", used_names
                )
                if isinstance(h, ListLoopHelper):
                    for j in range(len(h.accs)):
                        if h.shadows[j] is not None:
                            shadow_names[(h.id, j)] = sanitize(
                                f"{loop_names[h.id]}_e{j + 1}", used_names
                            )
                if isinstance(h, WhileLoopHelper):
                    while_aux_names[h.id] = (
                        sanitize(f"{loop_names[h.id]}_pres", used_names),
                        sanitize(f"{loop_names[h.id]}_dec", used_names),
                    )
        # `assert` obligations: one `f_assert_i` decl per site
        assert_names: dict[str, list[str]] = {}
        for fn in fns:
            if fn.asserts:
                assert_names[fn.name] = [
                    sanitize(f"{antt_names[fn.name]}_assert_{i + 1}", used_names)
                    for i in range(len(fn.asserts))
                ]
        renderer.ctx = _RenderCtx(
            fn_name="",
            param_names={},
            holes=holes,
            module_fns=module_fns,
            antt_names=antt_names,
            spec_names=spec_names,
            loop_helpers=loop_helpers,
            loop_names=loop_names,
            loop_spec_names=loop_spec_names,
            shadow_names=shadow_names,
            while_aux_names=while_aux_names,
            antt_ref_mods=ref_mods,
            spec_abbrev_names=spec_abbrev_names,
            spec_bodies=spec_bodies,
        )
        chunks: list[str] = []
        # spec/lemma abbrevs first (deps-ordered) — every later decl may
        # apply them. A lemma registers its tactic entry after its own
        # proof renders, so only earlier lemmas are in scope for it.
        for d in spec_decls:
            s_used = {spec_abbrev_names[d.name], *lemma_proof_names.values()}
            s_params = {p.name: sanitize(p.name, s_used) for p in d.params}
            proof_name = (
                lemma_proof_names[d.name]
                if d.kind == "lemma" and d.proof is None
                else None
            )
            chunks.append(
                renderer.render_spec_decl(
                    d, spec_abbrev_names[d.name], proof_name, s_params
                )
            )
            if d.kind == "lemma":
                if d.proof is not None:
                    renderer.ctx.lemmas.append(
                        (d.proof.decl, ref_mods[d.proof.path])
                    )
                else:
                    renderer.ctx.lemmas.append(
                        (lemma_proof_names[d.name], None)
                    )
        for fn in fns:
            antt_fn = antt_names[fn.name]
            for h in fn.loops:
                # helper + spec must precede the function that calls them
                h_used = {loop_names[h.id], loop_spec_names[h.id]}
                if isinstance(h, WhileLoopHelper):
                    pres, dec = while_aux_names[h.id]
                    h_used |= {pres, dec}
                    h_params = {
                        n: sanitize(n, h_used)
                        for n, _ in (*h.caps, *h.accs)
                    }
                    fuel = sanitize(
                        "k", {*h_params.values(), *h_used}
                    )
                    chunks.append(
                        renderer.render_while_helper(
                            h, loop_names[h.id], loop_spec_names[h.id],
                            pres, dec, h_params, fuel,
                        )
                    )
                    continue
                if isinstance(h, ListLoopHelper):
                    h_shadows = {
                        j: shadow_names[(h.id, j)]
                        for j in range(len(h.accs))
                        if h.shadows[j] is not None
                    }
                    h_used |= set(h_shadows.values())
                    elem_base = h.x_name if h.x_name.isidentifier() else "x"
                    h_params = {
                        LOOP_ELEM: sanitize(elem_base, h_used),
                        LOOP_REST: sanitize("rest", h_used),
                        LOOP_SRC: sanitize("xs", h_used),
                    }
                    for c, _ in h.caps:
                        h_params[LOOP_CAP + c] = sanitize(c, h_used)
                    for a in h.accs:
                        h_params[LOOP_ACC + a] = sanitize(a, h_used)
                    chunks.append(
                        renderer.render_list_loop_helper(
                            h, loop_names[h.id], loop_spec_names[h.id],
                            h_shadows, h_params,
                        )
                    )
                    continue
                h_params = {LOOP_FUEL: sanitize("f", h_used)}
                for c, _ in h.caps:
                    h_params[LOOP_CAP + c] = sanitize(c, h_used)
                for a in h.accs:
                    h_params[LOOP_ACC + a] = sanitize(a, h_used)
                chunks.append(
                    renderer.render_loop_helper(
                        h, loop_names[h.id], loop_spec_names[h.id], h_params
                    )
                )
            fn_used = {antt_fn}
            param_names = {p.name: sanitize(p.name, fn_used) for p in fn.params}
            if fn.recursive:
                worker, worker_spec, sizes = rec_names[fn.name]
                fuel = sanitize(
                    "k", {*param_names.values(), antt_fn, worker, worker_spec, *sizes}
                )
                chunks.append(
                    renderer.render_rec_function(
                        fn, antt_fn, spec_names[fn.name], worker, worker_spec,
                        sizes, param_names, fuel,
                    )
                )
            else:
                chunks.append(
                    renderer.render_function(
                        fn, antt_fn, spec_names[fn.name], param_names
                    )
                )
            for i, (cond, path) in enumerate(fn.asserts):
                chunks.append(
                    renderer._assert_decl(
                        fn, assert_names[fn.name][i], cond, path, param_names
                    )
                )
        imports = renderer.ctx.imports
        header = [f"-- Generated by PyAnTT from {module}.py — do not edit by hand."]
        for mod in sorted(imports):
            names = ", ".join(sorted(imports[mod]))
            header.append(f"from {mod} use {names}")
        files[f"src/{antt_mod}.antt"] = "\n".join(header) + "\n\n" + "\n".join(chunks)

    files["src/Lib.antt"] = (
        "-- Generated by PyAnTT.\n" + "".join(f"pub mod {m}\n" for m in lib_mods)
    )
    mounts = {
        "std": str(Path(antt_home) / "lib"),
        "native": str(Path(antt_home) / "lib" / "native"),
    }
    if _project_uses_float(decls):
        # RattleIntegers comes in transitively through RattleIeee's own
        # mounts; the generated modules only name RattleIeee.* directly.
        mounts["RattleIeee"] = str(_find_ieee(antt_home))
    for lib, root in ext_mounts.items():
        if lib == "pyantt":
            raise PyanttError(
                f"`pa.antt` references a library named `pyantt` ({root}), "
                "which clashes with the generated project's name"
            )
        if lib in mounts and mounts[lib] != root:
            raise PyanttError(
                f"`pa.antt` mounts the `{lib}` library at {root}, but that "
                f"mount name is already bound to {mounts[lib]}"
            )
        mounts[lib] = root
    files["antt-project.json"] = json.dumps(
        {
            "name": "pyantt",
            "mounts": mounts,
            "native-extensions": ["nat"],
        },
        indent=2,
    )
    return files
