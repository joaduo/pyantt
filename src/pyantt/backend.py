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
import struct
from dataclasses import dataclass, field
from pathlib import Path

from .errors import Loc, PyanttError
from .ir import Expr, Function, Sort, Ty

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
    "Bool": "std.Bool", "true": "std.Bool", "false": "std.Bool",
    "cond": "std.Bool", "not": "std.Bool", "beq": "std.Bool",
    "◌&&◌": "std.Bool", "◌||◌": "std.Bool",
    "◌≡◌": "std.Path",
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
# is imported as `fneg`.
_IMPORT_ALIAS = {"fneg": ("RattleIeee.Float", "neg")}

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

    def use(self, antt_name: str) -> None:
        if antt_name in _IMPORT_ALIAS:
            module, real = _IMPORT_ALIAS[antt_name]
            self.imports.setdefault(module, set()).add(f"{real} as {antt_name}")
            return
        module = _MODULE_OF.get(antt_name)
        if module is None:
            return  # prelude names need no import
        self.imports.setdefault(module, set()).add(antt_name)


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
        if kind == "call":
            name = self.ctx.antt_names[str(e.value)]
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "result":
            args = " ".join(self.ctx.param_names.values())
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
            else:
                self.ctx.use("beq")
                out = f"beq ({l}) ({r})"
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

    def _ty(self, ty: Ty) -> str:
        if ty is Ty.INT:
            self.ctx.use("ℤ")  # type: ignore[union-attr]
            return "ℤ"
        if ty is Ty.FLOAT:
            self.ctx.use("Float")  # type: ignore[union-attr]
            return "Float"
        self.ctx.use("Bool")  # type: ignore[union-attr]
        return "Bool"

    def render_function(
        self, fn: Function, antt_name: str, spec_name: str, param_names: dict[str, str]
    ) -> str:
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names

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
        lines.append(f"unfolding {antt_name}")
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
        sites = _call_sites(fn.body)
        instantiated: list[tuple[Function, Expr, list[Expr], list[Expr]]] = []
        for site in sites:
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

        trivial = not fn.ensures or all(
            e.kind == "pconst" and e.value for e in fn.ensures
        )
        if trivial and not instantiated:
            # goal is `Unit` / `Unit {0}` — `tt` proves it
            return f"?{spec_name}" if self.ctx.holes else "tt"  # type: ignore[union-attr]
        sets = ["linear"]
        trees = list(fn.ensures) + [fn.body] + list(fn.requires)
        for _, _, reqs, ens in instantiated:
            trees += reqs + ens
        if any(self._uses_divmod(t) for t in trees):
            sets.append("division")
            self.ctx.use("division")  # type: ignore[union-attr]
        self.ctx.use("linear")  # type: ignore[union-attr]
        if self.ctx.holes:  # type: ignore[union-attr]
            return f"?{spec_name}"
        lst = f"({', '.join(sets)})"
        final = "tt" if trivial else f"first_of (omega {lst}, grind {lst})"
        if not instantiated:
            return final

        lets: list[str] = []
        for callee, site, reqs, ens in instantiated:
            rq_names: list[str] = []
            for r in reqs:
                rq = _fresh("rq", taken)
                rlst = "(linear, division)" if self._uses_divmod(r) else "(linear)"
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
        return " ".join([*lets, final])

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


def _project_uses_float(functions: list[Function]) -> bool:
    for fn in functions:
        if fn.return_ty is Ty.FLOAT or any(p.ty is Ty.FLOAT for p in fn.params):
            return True
        trees = [fn.body, *fn.requires, *fn.ensures]
        if any(_expr_uses_float(t) for t in trees):
            return True
    return False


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


def render_project(
    functions: list[Function],
    antt_home: str,
    holes: bool = False,
) -> dict[str, str]:
    """Render all functions to {relative_path: text} for the AnTT project.

    With `holes`, every `*_spec` proof is `?<spec>` — checkable only under
    `antt check --allow-holes` or by hand-filling the holes.
    """
    by_module: dict[str, list[Function]] = {}
    for fn in functions:
        by_module.setdefault(fn.module, []).append(fn)

    files: dict[str, str] = {}
    lib_mods: list[str] = []
    for module, fns in sorted(by_module.items()):
        antt_mod = sanitize(module, set())
        lib_mods.append(antt_mod)
        renderer = _Renderer()
        fns = _topo_sort(fns)
        module_fns = {fn.name: fn for fn in fns}
        antt_names: dict[str, str] = {}
        used_names: set[str] = set()
        for fn in fns:
            antt_names[fn.name] = sanitize(fn.name, used_names)
        spec_names = {
            fn.name: sanitize(f"{antt_names[fn.name]}_spec", used_names) for fn in fns
        }
        renderer.ctx = _RenderCtx(
            fn_name="",
            param_names={},
            holes=holes,
            module_fns=module_fns,
            antt_names=antt_names,
            spec_names=spec_names,
        )
        chunks: list[str] = []
        for fn in fns:
            antt_fn = antt_names[fn.name]
            fn_used = {antt_fn}
            param_names = {p.name: sanitize(p.name, fn_used) for p in fn.params}
            chunks.append(
                renderer.render_function(fn, antt_fn, spec_names[fn.name], param_names)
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
    if _project_uses_float(functions):
        # RattleIntegers comes in transitively through RattleIeee's own
        # mounts; the generated modules only name RattleIeee.* directly.
        mounts["RattleIeee"] = str(_find_ieee(antt_home))
    files["antt-project.json"] = json.dumps(
        {
            "name": "pyantt",
            "mounts": mounts,
            "native-extensions": ["nat"],
        },
        indent=2,
    )
    return files
