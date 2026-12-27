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
from .ir import (
    LOOP_ACC,
    LOOP_CAP,
    LOOP_FUEL,
    Expr,
    Function,
    LoopHelper,
    Sort,
    Ty,
    ty_of_sort,
)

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
    "ℕ": "Prim.Native.Nat", "zero": "Prim.Native.Nat", "suc": "Prim.Native.Nat",
    "Bool": "std.Bool", "true": "std.Bool", "false": "std.Bool",
    "cond": "std.Bool", "not": "std.Bool", "beq": "std.Bool",
    "◌&&◌": "std.Bool", "◌||◌": "std.Bool",
    "Option": "std.Option", "Option-elim": "std.Option",
    "some": "std.Option", "none": "std.Option", "get_or": "std.Option",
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
    loop_helpers: dict[str, LoopHelper] = field(default_factory=dict)  # helper id -> LoopHelper
    loop_names: dict[str, str] = field(default_factory=dict)  # helper id -> antt name
    loop_spec_names: dict[str, str] = field(default_factory=dict)  # helper id -> spec name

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
        if kind == "loopcall":
            name = self.ctx.loop_names[str(e.value)]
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
        raise PyanttError(f"cannot render type kind {ty.kind!r}")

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
        for _, sort in h.caps:
            sig_tys.append(self._ty(_scalar_ty(sort)))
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
        for (c, sort), name in zip(h.caps, cap_binders):
            telescope.append(f"({name} : {self._ty(_scalar_ty(sort))})")
        for a, name in zip(h.accs, acc_binders):
            telescope.append(f"({name} : ℤ)")
        fuel_v = Expr("var", Sort.NAT, value=LOOP_FUEL)
        lhs_call = Expr(
            "loopcall", Sort.INT, value=h.id,
            children=(
                fuel_v,
                *(Expr("var", s, value=LOOP_CAP + c) for c, s in h.caps),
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
        ruleset = (
            "(linear, division)"
            if any(self._uses_divmod(d) for d in h.deltas)
            else "(linear)"
        )
        if any(self._uses_divmod(d) for d in h.deltas):
            self.ctx.use("division")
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

        # Loop helpers: for each `loopcall` site an `en` let instantiates
        # the helper's affine invariant at the actual fuel/cap/acc args:
        #   let en : (L fuel args).j ≡ acc_j + of_nat fuel · d_j [× …]
        #         = L_spec fuel args in
        # Callees inside instantiated Ψs get their own rq/en lets too.
        loop_lets: list[str] = []
        loop_goal_exprs: list[Expr] = []
        for site in _loop_sites(fn.body):
            h = self.ctx.loop_helpers[str(site.value)]  # type: ignore[union-attr]
            ncap = len(h.caps)
            pmap = {LOOP_FUEL: site.children[0]}
            pmap.update(
                {LOOP_CAP + c: a for (c, _), a in zip(h.caps, site.children[1:1 + ncap])}
            )
            pmap.update(
                {LOOP_ACC + a: e for a, e in zip(h.accs, site.children[1 + ncap:])}
            )
            en_exprs: list[Expr] = []
            for j, (a, d) in enumerate(zip(h.accs, h.deltas)):
                lhs = (
                    site
                    if len(h.accs) == 1
                    else Expr.proj(site, j)
                )
                psi = _subst_contract(_loop_psi(a, d), pmap, site)
                en_exprs.append(
                    Expr("cmp", Sort.PROP, value="==", children=(lhs, psi))
                )
                for cs in _call_sites(psi):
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
            loop_goal_exprs.extend(en_exprs)
            en_type = (
                en_exprs[0]
                if len(en_exprs) == 1
                else Expr("all", Sort.PROP, children=tuple(en_exprs))
            )
            en = _fresh("en", taken)
            app = f"{self.ctx.loop_spec_names[h.id]} {self._app_args(site.children)}"  # type: ignore[union-attr]
            loop_lets.append(f"let {en} : ({self.render(en_type)}) = {app} in")

        trivial = not fn.ensures or all(
            e.kind == "pconst" and e.value for e in fn.ensures
        )
        if trivial and not instantiated and not loop_lets:
            # goal is `Unit` / `Unit {0}` — `tt` proves it
            return f"?{spec_name}" if self.ctx.holes else "tt"  # type: ignore[union-attr]
        sets = ["linear"]
        trees = list(fn.ensures) + [fn.body] + list(fn.requires) + loop_goal_exprs
        for _, _, reqs, ens in instantiated:
            trees += reqs + ens
        if any(self._uses_divmod(t) for t in trees):
            sets.append("division")
            self.ctx.use("division")  # type: ignore[union-attr]
        self.ctx.use("linear")  # type: ignore[union-attr]
        if self.ctx.holes:  # type: ignore[union-attr]
            return f"?{spec_name}"
        # `up`-wrapped fuel sources need `one_part` (the ℤ→ℕ parts lemma)
        # in the tactic ruleset list for omega/grind to case-split.
        one_parts: list[Expr] = []
        for t in trees:
            _tonat_sources(t, one_parts)
        for q in dict.fromkeys(one_parts):
            self.ctx.use("one_part")  # type: ignore[union-attr]
            sets.append(f"one_part ({self.render(q)})")
        lst = f"({', '.join(sets)})"
        final = "tt" if trivial else f"first_of (omega {lst}, grind {lst})"
        if not instantiated and not loop_lets:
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
        return " ".join([*lets, *loop_lets, final])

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


def _expr_has_kind(e: Expr, kind: str) -> bool:
    return e.kind == kind or any(_expr_has_kind(c, kind) for c in e.children)


def _loop_sites(body: Expr) -> list[Expr]:
    """`loopcall` nodes in post-order (same discipline as `_call_sites`)."""
    out: list[Expr] = []
    seen: set[Expr] = set()

    def walk(e: Expr) -> None:
        for c in e.children:
            walk(c)
        if e.kind == "loopcall" and e not in seen:
            seen.add(e)
            out.append(e)

    walk(body)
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


def _project_uses_float(functions: list[Function]) -> bool:
    for fn in functions:
        if fn.return_ty == Ty.FLOAT or any(p.ty == Ty.FLOAT for p in fn.params):
            return True
        trees = [fn.body, *fn.requires, *fn.ensures]
        for h in fn.loops:
            trees += h.deltas
            if any(s is Sort.FLOAT for _, s in h.caps):
                return True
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
        loop_helpers: dict[str, LoopHelper] = {}
        loop_names: dict[str, str] = {}
        loop_spec_names: dict[str, str] = {}
        for fn in fns:
            for h in fn.loops:
                loop_helpers[h.id] = h
                loop_names[h.id] = sanitize(
                    f"{antt_names[fn.name]}_loop_{h.index}", used_names
                )
                loop_spec_names[h.id] = sanitize(
                    f"{loop_names[h.id]}_spec", used_names
                )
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
        )
        chunks: list[str] = []
        for fn in fns:
            antt_fn = antt_names[fn.name]
            for h in fn.loops:
                # helper + spec must precede the function that calls them
                h_used = {loop_names[h.id], loop_spec_names[h.id]}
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
