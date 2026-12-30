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
from pathlib import Path, PurePosixPath

from .errors import Loc, PyanttError
from .ir import (
    LFOLD_ACC,
    LFOLD_ELEM,
    LOOP_ACC,
    LOOP_CAP,
    LOOP_ELEM,
    LOOP_FUEL,
    LOOP_REST,
    LOOP_SRC,
    AnttRef,
    CalleeRef,
    Expr,
    Function,
    ListLoopHelper,
    LoopHelper,
    Sort,
    SpecDecl,
    SpecKind,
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
    "of_nat-add": "native.Int",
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
    "◌++◌": "std.List", "foldr": "std.List", "foldl": "std.List",
    "append-nil": "std.List", "append_assoc": "std.List",
    "length": "native.List", "get_elem?": "native.List",
    "take": "native.List", "drop": "native.List", "set": "native.List",
    "lengths": "native.List", "elements": "native.List",
    "◌≡◌": "std.Path", "sym": "std.Path", "refl": "std.Path",
    "ap": "std.Path", "subst": "std.Path", "◌∙◌": "std.Path",
    # native.Rat (ℚ — `fractions.Fraction`); operator/lemma names that
    # collide with native.Int's come in under `_IMPORT_ALIAS` `r*`.
    "ℚ": "native.Rat", "of_int": "native.Rat", "fraction": "native.Rat",
    "num": "native.Rat", "den": "native.Rat", "floor": "native.Rat",
    "ceil": "native.Rat", "reduce": "native.Rat", "sound": "native.Rat",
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
    # native.Rat — every operation name collides with native.Int's, so
    # ℚ arithmetic/comparison comes in `r`-prefixed.
    "radd": ("native.Rat", "◌+◌"), "rsub": ("native.Rat", "◌-◌"),
    "rmul": ("native.Rat", "◌*◌"), "rdiv": ("native.Rat", "◌/◌"),
    "rpow": ("native.Rat", "◌^◌"), "rneg": ("native.Rat", "neg"),
    "rinv": ("native.Rat", "inv"), "rabs": ("native.Rat", "abs"),
    "rmin": ("native.Rat", "min"), "rmax": ("native.Rat", "max"),
    "rleb": ("native.Rat", "leb"), "rltb": ("native.Rat", "ltb"),
    "reqb": ("native.Rat", "eqb"),
    "rle": ("native.Rat", "◌≤◌"), "rlt": ("native.Rat", "◌<◌"),
    # native.Rat lemmas usable from `tactics=` (re-exported from
    # FieldLaws/Order/Universal through `native.Rat`'s `use *`).
    "radd_comm": ("native.Rat", "add_comm"),
    "radd_assoc": ("native.Rat", "add_assoc"),
    "radd_zero": ("native.Rat", "add-zero"),
    "radd_neg": ("native.Rat", "add-neg"),
    "rmul_comm": ("native.Rat", "mul_comm"),
    "rmul_assoc": ("native.Rat", "mul_assoc"),
    "rmul_one": ("native.Rat", "mul-one"),
    "rmul_zero": ("native.Rat", "mul-zero"),
    "rzero_mul": ("native.Rat", "zero-mul"),
    "rmul_add": ("native.Rat", "mul-add"),
    "rmul_inv": ("native.Rat", "mul-inv"),
    "rle_refl": ("native.Rat", "≤_refl"),
    "rle_trans": ("native.Rat", "≤_trans"),
    "rle_antisymm": ("native.Rat", "≤_antisymm"),
    "rle_dec": ("native.Rat", "≤_dec"),
    "rlt_irrefl": ("native.Rat", "<_irrefl"),
    "rlt_trans": ("native.Rat", "<_trans"),
    "rlt_add_one": ("native.Rat", "<-add-one"),
    "rsub_one_lt": ("native.Rat", "sub-one-<"),
    "radd_mono": ("native.Rat", "add_mono"),
    "rmul_nonneg": ("native.Rat", "mul_nonneg"),
    "rmul_pos": ("native.Rat", "mul-pos"),
    "rzero_lt_one": ("native.Rat", "zero-lt-one"),
    "rle_stable": ("native.Rat", "stable"),
    "rle_total": ("native.Rat", "total"),
    "rinv_zero": ("native.Rat", "inv-zero"),
    "rof_int_hom": ("native.Rat", "of_int_hom"),
}

# Infix spelling -> antt name, for `tactics=`/`unfolds=` import scanning:
# `a ∙ b` in tactic text uses `◌∙◌`, `x ≤ y` uses `◌≤◌`, etc. The word
# tokenizer drops non-word characters, so operator names would never
# get their `use` line otherwise. First `◌…◌` entry per inner wins —
# the ℤ `◌≤◌` beats the native-ℕ alias, which comes in `r`-/`ₙ`-spelled.
_OPERATOR_INNERS: dict[str, str] = {}
for _n in (*_MODULE_OF, *_IMPORT_ALIAS):
    if _n.startswith("◌") and _n.endswith("◌") and len(_n) > 2:
        _OPERATOR_INNERS.setdefault(_n[1:-1], _n)
del _n

_FLOAT_BINOP_FN = {"+": "add", "-": "sub", "*": "mul", "/": "div"}
_FLOAT_CMP_FN = {"<": "lt", "<=": "le", ">": "lt", ">=": "le", "==": "eq", "!=": "ne"}

# The generated solver-instances module: `solver.Algebra`/`Ordered`/
# `Linear` records assembled for `native.Int.ℤ` — every field is an
# exported `native.Int` lemma, no new proofs (the spike doc's §3 shim,
# with the two import fixes the bundled lib needs: `refl` from std.Path
# and named `Ideals`/`Apart`). Emitted as `src/<solver_mod>.antt` only
# when a generated decl actually calls a solver (or in `--holes` manual
# mode, where it is the prime hand-proof tool).
_SOLVER_Z = """\
-- Generated by PyAnTT — solver record instances for `native.Int.ℤ`.
-- See docs/nonlinear-arithmetic-solver-spike.md §3.
from native.Int use ℤ, 𝟘, 𝟙, neg, of_nat, ◌+◌, ◌-◌, ◌*◌, ◌^◌, ◌<◌, ◌≤◌
use native.Int as Z
from std.Path use refl
from solver.Algebra use Ring, Semiring
from solver.Linarith use Linear, of_integers
from solver.Ordered use Ordered
from solver.Ring use Setting
use solver.Settings
use solver.Ideal
use solver.NormNum
from solver.Ideal use Ideals
from solver.NormNum use Apart

abbrev pub ℤ_semiring : Semiring ℤ
ℤ_semiring = record {
  𝟘 = 𝟘; 𝟙 = 𝟙; ◌+◌ = ◌+◌; ◌*◌ = ◌*◌; ◌^◌ = ◌^◌; nat = of_nat;
  recip = λ a. a;            -- lawless field; identity is fine
  add_assoc = Z.add_assoc; add_comm = Z.add_comm; add-zero = Z.add-zero;
  mul_assoc = Z.mul_assoc; mul_comm = Z.mul_comm; mul-one = Z.mul-one;
  mul-zero = Z.mul-zero; mul-add = Z.mul-add;
  pow-zero = Z.pow-zero; pow-suc = Z.pow-suc;
  nat-zero = refl;           -- 𝟘 reduces to of_nat 0
  nat-suc = Z.of_nat-suc;
}

abbrev pub ℤ_ring : Ring ℤ
ℤ_ring = record {
  semiring = ℤ_semiring; neg = neg; ◌-◌ = ◌-◌;
  add-neg = Z.add-neg; sub-eq = λ a b. refl;   -- x - y ≜ x + neg y
}

abbrev pub ℤ_ordered : Ordered ℤ_ring
ℤ_ordered = record {
  ◌≤◌ = ◌≤◌; ◌<◌ = ◌<◌;
  le_trans = λ a b c. Z.≤_trans; le_antisymm = λ a b. Z.≤_antisymm;
  le_of_lt = λ a b. Z.≤_of_<; not_le_of_lt = λ a b. Z.not-≤_of_<;
  lt_of_not_le = λ a b. Z.<_of_not-≤; le_of_not_lt = λ a b. Z.≤_of_not-<;
  add-le-add_right = λ a b c h. Z.add-le-add_right h c;
  mul_nonneg = λ a b. Z.mul_nonneg; mul_pos = λ a b. Z.mul-pos;
  zero_lt_one = Z.zero-lt-one;
}

-- x < y is literally x + 𝟙 ≤ y in native.Int — step is the identity.
abbrev pub ℤ_linear : Linear ℤ
ℤ_linear = of_integers ℤ_ring ℤ_ordered (λ x y h. h)

instance abbrev pub ℤ_setting : Setting ℤ      -- for `ring`, `normal`
ℤ_setting = Settings.of_ring ℤ_ring

instance abbrev ℤ_ideals : Ideals ℤ            -- for `ideal (given ℤ …)`
ℤ_ideals = Ideal.of_ring ℤ_ring

instance abbrev ℤ_apart : Apart ℤ              -- for `apart`
ℤ_apart = NormNum.of_ring ℤ_ring (solver.Ordered.char_zero ℤ_ordered)
"""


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


def _antt_mod_name(module: str) -> str:
    """The AnTT module name for a python module — `sub.x` -> `sub__x`
    (AnTT module names are flat inside `pub mod` declarations)."""
    return sanitize(module.replace(".", "__"), set())


def _module_file(module: str) -> str:
    """`sub.x` -> `sub/x.py` — the source file a module came from
    (for `--` provenance comments)."""
    return module.replace(".", "/") + ".py"


@dataclass
class _RenderCtx:
    fn_name: str
    param_names: dict[str, str]  # python name -> antt name
    holes: bool = False  # emit `?<spec>` holes instead of tactic proofs
    imports: dict[str, set[str]] = field(default_factory=dict)
    # the module being emitted, and the checked package's module map:
    module: str = ""  # python module name ("" = the anonymous single file)
    mods: dict[str, str] = field(default_factory=dict)  # python module -> antt module
    mod_uses: set[str] = field(default_factory=set)  # antt modules needing `use pyantt.X`
    # foreign modules' antt names — binders/decls must not shadow them
    # (a param named `core` would make `core.f` unresolvable)
    quals: frozenset[str] = frozenset()
    # name tables span the whole checked package — `call`/`specref` values
    # are CalleeRefs into any module:
    module_fns: dict[CalleeRef, Function] = field(default_factory=dict)
    antt_names: dict[CalleeRef, str] = field(default_factory=dict)  # CalleeRef -> antt name
    spec_names: dict[CalleeRef, str] = field(default_factory=dict)  # CalleeRef -> its spec's name
    loop_helpers: dict[str, "LoopHelper | ListLoopHelper | WhileLoopHelper"] = field(default_factory=dict)
    loop_names: dict[str, str] = field(default_factory=dict)  # helper id -> antt name
    loop_spec_names: dict[str, str] = field(default_factory=dict)  # helper id -> spec name
    shadow_names: dict[tuple[str, int], str] = field(default_factory=dict)  # (helper id, acc j) -> E name
    # (helper id, acc j) -> (fold-char name, property name, lenle name,
    # elems name) — the induction scaffolding emitted with each shadow
    # `E`; `""` means the decl is not emitted for that acc.
    shadow_aux_names: dict[tuple[str, int], tuple[str, str, str, str]] = field(default_factory=dict)
    # (helper id, acc j) -> fold function name `F_j` — for `"fold"` accs
    fold_names: dict[tuple[str, int], str] = field(default_factory=dict)
    # (helper id, acc j) -> `F_j_fold` name — the `≡ foldl` characterization
    fold_char_names: dict[tuple[str, int], str] = field(default_factory=dict)
    # complementary filter-shadow families: member helper id -> family
    # (for spec `en`-let injection), emit-site helper id -> families
    # whose `<fn>_lensum` decl that helper's block closes with
    lensum_members: dict[str, "_LensumFamily"] = field(default_factory=dict)
    lensum_emit: dict[str, list["_LensumFamily"]] = field(default_factory=dict)
    # helper id -> (preservation name, decrease name) for `while` helpers
    while_aux_names: dict[str, tuple[str, str]] = field(default_factory=dict)
    antt_ref_mods: dict[str, str] = field(default_factory=dict)  # resolved path -> qualified module
    # user record types (@dataclass(frozen=True)) across the package:
    record_names: dict[tuple[str, str], str] = field(default_factory=dict)  # (module, py class) -> antt name
    record_fields: dict[tuple[str, str], dict[str, str]] = field(default_factory=dict)  # -> {py field -> antt field}
    # @pa.spec/@pa.lemma decls across the package:
    spec_abbrev_names: dict[CalleeRef, str] = field(default_factory=dict)  # CalleeRef -> abbrev antt name
    spec_bodies: dict[CalleeRef, "SpecDecl"] = field(default_factory=dict)  # specref chasing
    # tactic entries contributed by @pa.lemma: (entry name, ext module or
    # None for a same-module generated proof decl). Emission order = the
    # lemmas' source order; while a lemma's own proof renders, this holds
    # only the earlier entries (no self-reference).
    lemmas: list[tuple[str, str | None]] = field(default_factory=list)
    # qualified name of the generated solver-instances module
    # (`pub mod` in Lib.antt) — imported only when a decl's proof uses a
    # `solver` lib call or a `solver.OrderLaws` search ruleset.
    solver_mod: str = "pyantt.SolverZ"
    # recursion encoding (set while rendering a recursive fn's worker):
    # `workers` maps the refs whose `call` nodes re-emit as worker calls
    # (`<worker> <fuel> args`) — the self-ref of a single recursive fn,
    # or every member of a mutual group; `worker_specs` maps them to
    # their `f_rec_spec` names (the IH entries of a clause proof).
    workers: dict[CalleeRef, str] = field(default_factory=dict)
    worker_specs: dict[CalleeRef, str] = field(default_factory=dict)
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

    def use_ext(self, module: str, name: str, alias: str | None = None) -> None:
        """`from <module> use <name>` (or `<name> as <alias>`) for a
        `pa.antt`-mounted library."""
        self.imports.setdefault(module, set()).add(
            f"{name} as {alias}" if alias else name
        )

    def qual(self, mod: str, name: str) -> str:
        """`name` of python module `mod` — bare in this module, else
        `<mod>.<name>` qualified (recording the `use pyantt.<mod>` line)."""
        if mod == self.module:
            return name
        q = self.mods[mod]
        self.mod_uses.add(q)
        return f"{q}.{name}"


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
            # `pa.antt(path, decl)(args)` — emit `decl args…` verbatim (or
            # the `as_` rename); the decl's module (resolved and mounted
            # by render_project) is imported and the decl named on the
            # spec's `unfolding` line.
            ref = e.value
            assert isinstance(ref, AnttRef)
            self.ctx.use_ext(
                self.ctx.antt_ref_mods[ref.path], ref.decl, ref.asname
            )
            name = ref.asname or ref.decl
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "specref":
            # `name(args)` — an applied @pa.spec/@pa.lemma abbrev.
            ref = e.value
            assert isinstance(ref, CalleeRef)
            name = self.ctx.qual(ref.module, self.ctx.spec_abbrev_names[ref])
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "call":
            ref = e.value
            assert isinstance(ref, CalleeRef)
            # Inside a fuel worker a call into the recursion group (self
            # or mutual sibling) is `<member>_rec <fuel> args`.
            if self.ctx.fuel_name and ref in self.ctx.workers:
                name = self.ctx.workers[ref]
                args = self._app_args(e.children)
                return f"{name} {self.ctx.fuel_name} {args}".rstrip()
            name = self.ctx.qual(ref.module, self.ctx.antt_names[ref])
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
        if kind == "foldcall":
            # a generated fold function `F_j` — value is (helper id, j);
            # children: (source, *cap args, acc arg)
            name = self.ctx.fold_names[(str(e.value[0]), e.value[1])]
            return f"{name} {self._app_args(e.children)}"
        if kind == "proj":
            return f"({self.render(e.children[0])}).{e.value}"
        if kind == "attr":
            # `.f` on a `record` — the antt field name is scoped to the
            # record type of the inner expression.
            rty = e.children[0].ty
            fname = self.ctx.record_fields[(rty.module, rty.name)][str(e.value)]
            return f"({self.render(e.children[0])}).{fname}"
        if kind == "record":
            # `record { f = e; … }` — children are in declaration order.
            assert e.ty is not None
            fields = self.ctx.record_fields[(e.ty.module, str(e.value))]
            parts = []
            for f, c in zip(e.ty.fields, e.children):
                s = self.render(c)
                if " " in s and not s.startswith("("):
                    s = f"({s})"
                parts.append(f"{fields[f]} = {s}")
            return "(record { " + "; ".join(parts) + " })"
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
            if e.sort is Sort.RAT:
                self.ctx.use("rneg")
                return f"rneg ({self.render(e.children[0])})"
            self.ctx.use("neg")
            return f"neg ({self.render(e.children[0])})"
        if kind == "ofint":
            self.ctx.use("of_int")
            return f"of_int ({self.render(e.children[0])})"
        if kind == "frac":
            self.ctx.use("fraction")
            return f"fraction ({self.render(e.children[0])}) {e.value}"
        if kind == "rnum":
            self.ctx.use("num")
            return f"num ({self.render(e.children[0])})"
        if kind == "rden":
            self.ctx.use("of_nat")
            self.ctx.use("den")
            return f"of_nat (den ({self.render(e.children[0])}))"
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
            if e.sort is Sort.RAT:
                fn = {"+": "radd", "-": "rsub", "*": "rmul", "/": "rdiv", "**": "rpow"}[op]
                self.ctx.use(fn)
                return f"({fn} ({self.render(e.children[0])}) ({self.render(e.children[1])}))"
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
        if kind == "drop":
            # `match` cons-tail `drop (up k) xs` (native.List takes ℕ first)
            self.ctx.use("drop")
            self.ctx.use("up")
            return (
                f"drop (up ({self.render(e.children[1])})) "
                f"({self.render(e.children[0])})"
            )
        if kind == "lfold":
            # `pa.sum` / generated fold facts — `foldr (λ x a. step)
            # init src` / `foldl (λ a x. step) init src`: `step`'s
            # LFOLD_ELEM/LFOLD_ACC vars render as the λ binders.
            src, init, step = e.children
            ctx = self.ctx
            xb = sanitize("x", self._binder_taken())
            ab = sanitize("a", self._binder_taken() | {xb})
            old_e = ctx.param_names.get(LFOLD_ELEM)
            old_a = ctx.param_names.get(LFOLD_ACC)
            ctx.param_names[LFOLD_ELEM] = xb
            ctx.param_names[LFOLD_ACC] = ab
            try:
                step_s = self.render(step)
            finally:
                if old_e is None:
                    del ctx.param_names[LFOLD_ELEM]
                else:
                    ctx.param_names[LFOLD_ELEM] = old_e
                if old_a is None:
                    del ctx.param_names[LFOLD_ACC]
                else:
                    ctx.param_names[LFOLD_ACC] = old_a
            src_s, init_s = self._app_args((src,)), self._app_args((init,))
            if e.value == "r":
                ctx.use("foldr")
                return f"(foldr (λ {xb} {ab}. {step_s}) {init_s} {src_s})"
            ctx.use("foldl")
            return f"(foldl (λ {ab} {xb}. {step_s}) {init_s} {src_s})"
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
        for pair in ctx.shadow_aux_names.values():
            taken.update(n for n in pair if n)
        taken.update(ctx.fold_names.values())
        taken.update(ctx.fold_char_names.values())
        for fam in ctx.lensum_members.values():
            taken.add(fam.name)
        taken.update(ctx.quals)
        taken.add(ctx.fn_name)
        taken.update(ctx.workers.values())
        taken.update(ctx.worker_specs.values())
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
            elif child_sort is Sort.RAT:
                test = {"<": "rltb", "<=": "rleb", ">": "rltb", ">=": "rleb", "==": "reqb", "!=": "reqb"}[op]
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
            if child_sort is Sort.RAT:
                # ℚ `≤`/`<` are `Type 0` props — applied prefix (the
                # aliased `rle`/`rlt` avoid clashing with ℤ's `◌≤◌`).
                fn = "rlt" if op in ("<", ">") else "rle"
                self.ctx.use(fn)
                a, b = (l, r) if op in ("<", "<=") else (r, l)
                return f"{fn} ({a}) ({b})"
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
        spec's `let` bindings) and inside applied @pa.spec bodies —
        plus the function's own `unfolds=` names (emitted verbatim:
        `lib.mod.decl` resolves through the mounts; a bare name already
        known to the name tables gets its `use` import — and a name
        spelling an already-referenced `pa.antt` decl, bare or
        mount-qualified, is dropped rather than doubled)."""
        trees = [*fn.requires, *fn.ensures]
        for callee in fn.calls:
            cf = self.ctx.module_fns.get(callee)
            if cf is not None:
                trees += [*cf.requires, *cf.ensures]
        trees += self._spec_bodies(trees)
        refs = _ext_refs(*trees)
        out = sorted({(r.asname or r.decl) for r in refs})
        # An `unfolds=` name that spells an already-referenced `pa.antt`
        # decl — bare or mount-qualified (`specs.root.root_spec`) — is a
        # no-op, not a second `unfolding` entry (antt: "named twice").
        covered = set(out)
        for r in refs:
            covered.add(r.decl)
            covered.add(f"{self.ctx.antt_ref_mods[r.path]}.{r.decl}")
        for name in fn.unfolds:
            self.ctx.use(name)  # type: ignore[union-attr]
            if name not in covered:
                out.append(name)
        return out

    def _spec_bodies(self, trees: list[Expr]) -> list[Expr]:
        """Bodies of the @pa.spec/@pa.lemma abbrevs applied in `trees`
        (transitively — a spec may apply another spec)."""
        out: list[Expr] = []
        seen: set[CalleeRef] = set()

        def walk(e: Expr) -> None:
            if e.kind == "specref":
                ref = e.value
                assert isinstance(ref, CalleeRef)
                if ref not in seen:
                    seen.add(ref)
                    decl = self.ctx.spec_bodies.get(ref)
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
        need a `use` line: bundled-lib rulesets/lemmas (`_MODULE_OF`),
        external @pa.lemma proof decls (`ctx.lemmas`), and the solver's
        `search` rulesets (`positive`/`monotone` — the only solver-lib
        entries `first_of` admits)."""
        lemma_mods = {name: mod for name, mod in self.ctx.lemmas}
        for tok in re.split(r"[^\w'\-]+", text):
            if not tok:
                continue
            if tok in _MODULE_OF or tok in _IMPORT_ALIAS:
                self.ctx.use(tok)
            if tok in ("positive", "monotone"):
                self._use_search_ruleset(tok)
            mod = lemma_mods.get(tok)
            if mod is not None:
                self.ctx.use_ext(mod, tok)
        # Operator infix spellings (`a ∙ b`, `x ≤ y`): the token loop
        # above drops non-word characters, so scan for the inner parts
        # of `◌…◌` names separately.
        for inner, name in _OPERATOR_INNERS.items():
            if re.search(
                rf"(?<![\w'\-]){re.escape(inner)}(?![\w'\-])", text
            ):
                self.ctx.use(name)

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
            lines.append(f"-- {_module_file(decl.module)}:{decl.loc.line} @pa.{decl.kind}")
        tys = [self._ty(p.ty) for p in decl.params]
        tys.append("Type 0")
        lines.append(f"abbrev pub {abbrev_name} : {' → '.join(tys)}")
        self.ctx.fn_name = abbrev_name  # `pa.var.result` can't appear (frontend rejects)
        binders = " ".join(param_names[p.name] for p in decl.params)
        lines.append(f"{abbrev_name} {binders} = ({self.render(decl.body)})".rstrip())
        lines.append("")
        if decl.kind == SpecKind.LEMMA and proof_name is not None:
            telescope = [
                f"({param_names[p.name]} : {self._ty(p.ty)})" for p in decl.params
            ]
            app = f"{abbrev_name} {binders}".rstrip()
            lines.append(f"pub {proof_name} : {' → '.join(telescope)} → {app}" if telescope
                         else f"pub {proof_name} : {app}")
            # a list-typed param gives the proof spine-induction
            # scaffolding — `[]`/`∷` clauses with the IH available to the
            # step's cascade (except for `forall` bodies, whose IH makes
            # grind instantiate the same ∀-prop unboundedly — pointwise
            # props don't need it anyway).
            list_idx = next(
                (i for i, p in enumerate(decl.params) if p.ty.listish),
                None,
            )
            if list_idx is None:
                if self.ctx.holes:
                    lines.append(f"{proof_name} {binders} = ?{proof_name}".rstrip())
                else:
                    trees = [decl.body]

                    def _lemma_cascade() -> str:
                        lst = f"({', '.join(self._arith_args(trees, []))})"
                        return (
                            f"first_of (omega {lst}, "
                            f"grind {lst}{_grind_budget(trees)})"
                        )

                    proof = self._solver_spec_proof(
                        [decl.body], [], _lemma_cascade
                    )
                    lines.append(f"{proof_name} {binders} = {proof}".rstrip())
            else:
                self.ctx.use("[]")
                self.ctx.use("◌∷◌")
                binder_names = [param_names[p.name] for p in decl.params]
                taken = self._binder_taken() | {proof_name}
                xb = sanitize("x", taken)
                rb = sanitize("rest", taken)
                pre = " ".join(binder_names[:list_idx])
                post = " ".join(binder_names[list_idx + 1:])
                base_lhs = " ".join(s for s in (pre, "[]", post) if s)
                step_lhs = " ".join(s for s in (pre, f"({xb} ∷ {rb})", post) if s)
                if self.ctx.holes:
                    lines.append(f"{proof_name} {base_lhs} = ?{proof_name}_base")
                    lines.append(f"{proof_name} {step_lhs} = ?{proof_name}_step")
                else:
                    trees = [decl.body]
                    ih = " ".join(
                        [proof_name, *binder_names[:list_idx], rb,
                         *binder_names[list_idx + 1:]]
                    )
                    ih_ok = not _expr_has_kind(decl.body, "forall") and not any(
                        _expr_has_kind(t, "forall") for t in self._spec_bodies(trees)
                    )

                    def _lemma_cascade(extra: str = "") -> str:
                        args = self._arith_args(trees, [])
                        if extra:
                            args = [*args, extra]
                        lst = f"({', '.join(args)})"
                        return (
                            f"first_of (omega {lst}, "
                            f"grind {lst}{_grind_budget(trees)})"
                        )

                    base = self._solver_spec_proof(
                        [decl.body], [], lambda: _lemma_cascade()
                    )
                    step = self._solver_spec_proof(
                        [decl.body], [],
                        lambda: _lemma_cascade(ih if ih_ok else ""),
                    )
                    lines.append(f"{proof_name} {base_lhs} = {base}")
                    lines.append(f"{proof_name} {step_lhs} = {step}")
            lines.append("")
        return "\n".join(lines)

    def _ty(self, ty: Ty) -> str:
        if ty.kind == "int" or ty.kind == "bint":
            # `bint` (`class U8(int)`) is nominal in the source model but
            # plain `ℤ` on the AnTT side — its bound lives in the
            # generated contract clauses, never in the sort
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
        if ty.kind == "list" or ty.kind in ("str", "bytes"):
            # `str`/`bytes` are `List ℤ` of code points
            if not ty.args:
                raise PyanttError(
                    "cannot render `list[?]` — the element type is unknown"
                )
            self.ctx.use("List")  # type: ignore[union-attr]
            inner = self._ty(ty.args[0])
            if " " in inner and not inner.startswith("("):
                inner = f"({inner})"
            return f"List {inner}"
        if ty.kind == "rat":
            self.ctx.use("ℚ")  # type: ignore[union-attr]
            return "ℚ"
        if ty.kind == "record":
            name = self.ctx.record_names[(ty.module, ty.name)]  # type: ignore[union-attr]
            return self.ctx.qual(ty.module, name)  # type: ignore[union-attr]
        raise PyanttError(f"cannot render type kind {ty.kind!r}")

    def render_function(
        self, fn: Function, antt_name: str, spec_name: str, param_names: dict[str, str]
    ) -> str:
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        self.ctx.workers = {}
        self.ctx.worker_specs = {}
        self.ctx.fuel_name = ""

        lines: list[str] = []
        if fn.loc:
            lines.append(f"-- {_module_file(fn.module)}:{fn.loc.line} `{fn.name}`")
        # signature: anonymous telescope of param types -> return type
        tys = [self._ty(p.ty) for p in fn.params]
        tys.append(self._ty(fn.return_ty))
        sig = " → ".join(tys) if tys else "Unit"
        lines.append(f"pub {antt_name} : {sig}")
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
        lines.append(f"pub {spec_name} : {spec_sig}")
        unfold_names = [antt_name, *self._loop_unfolds(fn)]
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
        taken = set(clause_args) | set(self.ctx.antt_names.values()) | set(self.ctx.quals)
        for _ in fn.requires:
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        proof = self._proof(fn, spec_name, taken, clause_args[len(fn.params):])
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
        self.ctx.workers = {}
        self.ctx.worker_specs = {}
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

    def _loop_unfolds(self, fn: "Function") -> list[str]:
        """`unfolding` names for a function's spec: each loop helper plus
        the `F_j` fold functions its `"fold"` accumulators reduce
        through (a fold's invariant `ψ_j` is `F_j`-applied, so spec
        proofs must open it)."""
        names: list[str] = []
        for h in fn.loops:
            names.append(self.ctx.loop_names[h.id])
            if isinstance(h, ListLoopHelper):
                names.extend(
                    self.ctx.fold_names[(h.id, j)]
                    for j in range(len(h.accs))
                    if h.acc_ops[j] == "fold"
                )
        return names

    def render_list_loop_helper(
        self,
        h: ListLoopHelper,
        antt_name: str,
        spec_name: str,
        shadow_names: dict[int, str],
        shadow_aux: dict[int, tuple[str, str, str, str]],
        fold_names: dict[int, str],
        fold_char_names: dict[int, str],
        param_names: dict[str, str],
        lensum_families: "tuple[_LensumFamily, ...] | list[_LensumFamily]" = (),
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

        F_j : List T → capTys… → accTy_j → accTy_j     -- "fold" accs only
        F_j [] c… a = a
        F_j (x ∷ rest) c… a = F_j rest c… σ_j          -- σ_j reads a

        F_j_fold : (ys : List T) → (c…) → (a : accTy_j)
                   → F_j ys c… a ≡ foldl (λ a x. σ_j) a ys
        F_j_fold [] c… a = refl
        F_j_fold (x ∷ rest) c… a = F_j_fold rest c… σ_j

        -- induction scaffolding per shadow — both clause-proved
        -- (`?`s under `--holes`):
        E_j_fold : (ys : List T) → (c…) → E_j ys c… ≡ foldr (λ x a. d_j ⊕ a) e₀ ys
        E_j_fold [] c… = refl
        E_j_fold (x ∷ rest) c… = omega (linear, IH) | grind (append_assoc, IH)

        E_j_nonneg : (ys : List T) → (c…) → (h : (x : T) → 𝟘 ≤ d_j) → 𝟘 ≤ E_j ys c…   [int acc]
        E_j_nonneg [] c… h = omega (linear)
        E_j_nonneg (x ∷ rest) c… h = omega (linear, h x, IH)

        E_j_length : (ys : List T) → (c…) → (h : (x : T) → len d_j ≡ 𝟙)
                     → len (E_j ys c…) ≡ len ys                                       [list acc]
        E_j_length [] c… h = omega (linear)
        E_j_length (x ∷ rest) c… h = omega (linear, elements, lengths, h x, IH)

        L_spec : (xs : List T) → (c : T)… → (a : T)… → (L xs c a).j ≡ ψ_j [×…]
        unfolding L E_j…
        L_spec [] c… a… = omega (linear) | sym (append-nil a) [per-acc tuple]
        L_spec (x ∷ rest) c… a… = omega (linear, IH) | grind (append_assoc, IH)
        ```

        `param_names` maps binder keys (`elem`, `rest`, `src`, `cap:<n>`,
        `acc:<n>`) to antt names; `shadow_names` maps acc index -> E name
        for the accs whose deltas depend on the element; `shadow_aux`
        maps acc index -> (fold decl name, property decl name, lenle
        decl name, elems decl name) for the same accs (`""` for decls
        that don't exist); `lensum_families` are the complementary
        families whose `<fn>_lensum` decl this helper's block closes
        with.
        """
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        self.ctx.workers = {}
        self.ctx.worker_specs = {}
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

        # steps `a ⊕ d` — shared by the ∷ clause and the spec's IH call;
        # a `"fold"` acc's step is its whole residual σ (which reads
        # `a` itself — `a ↦ σ`)
        steps = []
        for j, (op, d, ty) in enumerate(zip(h.acc_ops, h.deltas, h.acc_tys)):
            v = acc_var(j)
            if op == "fold":
                steps.append(d)
            elif op == "++":
                steps.append(Expr("append", Sort.LIST, children=(v, d), ty=ty))
            else:
                steps.append(Expr("binop", Sort.INT, value=op, children=(v, d), ty=ty))
        step_args = self._app_args(tuple(steps))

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

        # shadow spec-functions `E_j` — one per element-dependent delta —
        # each followed by its induction scaffolding: `E_fold` (foldr
        # characterization) and a named `E_nonneg`/`E_length` conditional
        # property decl — both proved by the same spine recursion as
        # `L_spec` (`?`s under `--holes`, where they are the manual
        # channel's fill targets).
        rest_var = Expr("var", Sort.LIST, value=LOOP_REST, ty=Ty.list(h.elem_ty))
        src_var = Expr("var", Sort.LIST, value=LOOP_SRC, ty=Ty.list(h.elem_ty))
        cap_vars = [
            Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps
        ]
        entries = self._lemma_entries()
        lin = "linear" + (", " + ", ".join(entries) if entries else "")
        cap_tele = "".join(
            f"({n} : {self._ty(t)}) → " for (c, t), n in zip(h.caps, cap_binders)
        )
        for j, e_name in shadow_names.items():
            sh = h.shadows[j]
            assert sh is not None
            ty = h.acc_tys[j]
            sig = " → ".join([list_ty, *(self._ty(t) for _, t in h.caps), self._ty(ty)])
            lines.append(f"{e_name} : {sig}")
            zero = Expr.list((), ty=ty) if ty.listish else Expr.const(0)
            lines.append(f"{e_name} [] {' '.join(cap_binders)} = {self.render(zero)}".rstrip())
            e_rec = Expr(
                "shadowcall", ty.sort, value=(h.id, j),
                children=(rest_var, *cap_vars), ty=ty,
            )
            if ty.listish:
                e_step = Expr("append", Sort.LIST, children=(sh, e_rec), ty=ty)
            else:
                e_step = Expr("binop", Sort.INT, value="+", children=(sh, e_rec), ty=ty)
            lines.append(
                f"{e_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {self.render(e_step)}".rstrip()
            )
            lines.append("")

            # ---- scaffolding ------------------------------------------------
            fold_name, prop_name, lenle_name, elems_name = shadow_aux[j]
            e_app = Expr(
                "shadowcall", ty.sort, value=(h.id, j),
                children=(src_var, *cap_vars), ty=ty,
            )
            e_app_s = self.render(e_app)
            sh_s = self.render(sh)
            aux_taken = self._binder_taken() | {
                n for n in (fold_name, prop_name, lenle_name, elems_name) if n
            }
            a_name = sanitize("a", aux_taken)
            h_name = sanitize("h", aux_taken)
            is_list = ty.listish

            # `E ys c… ≡ foldr (λ x a. d ⊕ a) e₀ ys` — proved by the same
            # spine clauses as `L_spec` (`?`s under `--holes` — `refl`
            # imported anyway so the hand fill can use it).
            self.ctx.use("foldr")
            self.ctx.use("refl")
            self.ctx.use("◌≡◌")
            step_fn = f"(λ {x} {a_name}. {sh_s} {'++' if is_list else '+'} {a_name})"
            lines.append(
                f"{fold_name} : ({src} : {list_ty}) → {cap_tele}"
                f"({e_app_s} ≡ foldr {step_fn} {self.render(zero)} {src})"
            )
            lines.append(f"unfolding {e_name}")
            fold_ih = f"{fold_name} {rest} {' '.join(cap_binders)}".rstrip()
            if self.ctx.holes:
                lines.append(f"{fold_name} [] {' '.join(cap_binders)} = ?{fold_name}_base".rstrip())
                lines.append(
                    f"{fold_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = ?{fold_name}_step".rstrip()
                )
            else:
                if is_list:
                    fold_step = (
                        f"grind (append_assoc{', ' + ', '.join(entries) if entries else ''}, "
                        f"{fold_ih}){_grind_budget([sh])}"
                    )
                else:
                    fold_step = f"omega ({lin}, {fold_ih})"
                lines.append(f"{fold_name} [] {' '.join(cap_binders)} = refl".rstrip())
                lines.append(
                    f"{fold_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {fold_step}".rstrip()
                )
            lines.append("")

            # named property decl — the conditional, always-true
            # statement (`∀x. 𝟘 ≤ d → 𝟘 ≤ E ys` / `∀x. len d ≡ 𝟙 →
            # len (E ys) ≡ len ys`), proved by spine induction; under
            # `--holes` its clauses are the manual channel's `?`s.
            self.ctx.use("◌≡◌")
            self.ctx.use("linear")  # prop proofs are `omega (linear, …)`
            prop_ih = f"{prop_name} {rest} {' '.join(cap_binders)} {h_name}".rstrip()
            if is_list:
                self.ctx.use("𝟙")
                self.ctx.use("elements")
                self.ctx.use("lengths")
                premise = f"({x} : {self._ty(h.elem_ty)}) → {self.render(Expr('len', Sort.INT, children=(sh,), ty=Ty.INT))} ≡ 𝟙"
                concl = (
                    f"{self.render(Expr('len', Sort.INT, children=(e_app,), ty=Ty.INT))} ≡ "
                    f"{self.render(Expr('len', Sort.INT, children=(src_var,), ty=Ty.INT))}"
                )
                prop_step = f"omega ({lin}, elements, lengths, {h_name} {x}, {prop_ih})"
            else:
                self.ctx.use("𝟘")
                self.ctx.use("◌≤◌")
                premise = f"({x} : {self._ty(h.elem_ty)}) → 𝟘 ≤ {sh_s}"
                concl = f"𝟘 ≤ {e_app_s}"
                prop_step = f"omega ({lin}, {h_name} {x}, {prop_ih})"
            lines.append(
                f"{prop_name} : ({src} : {list_ty}) → {cap_tele}"
                f"({h_name} : ({premise})) → ({concl})"
            )
            lines.append(f"unfolding {e_name}")
            if self.ctx.holes:
                lines.append(
                    f"{prop_name} [] {' '.join(cap_binders)} {h_name} = ?{prop_name}_base".rstrip()
                )
                lines.append(
                    f"{prop_name} ({x} ∷ {rest}) {' '.join(cap_binders)} {h_name} = ?{prop_name}_step".rstrip()
                )
            else:
                lines.append(
                    f"{prop_name} [] {' '.join(cap_binders)} {h_name} = omega ({lin})".rstrip()
                )
                lines.append(
                    f"{prop_name} ({x} ∷ {rest}) {' '.join(cap_binders)} {h_name} = {prop_step}".rstrip()
                )
            lines.append("")

            # `len (E ys c…) ≤ len ys` — auto-provable for deltas that
            # append at most one element per step (`cond`-guarded
            # appends, empty appends); unconditional singleton deltas get
            # the stronger `len ≡` from `E_length` instead. Both facts
            # are let into the owner spec's proof at each call site.
            if lenle_name:
                self.ctx.use("◌≤◌")
                lenle_ih = f"{lenle_name} {rest} {' '.join(cap_binders)}".rstrip()
                lines.append(
                    f"{lenle_name} : ({src} : {list_ty}) → {cap_tele}"
                    f"({self.render(Expr('len', Sort.INT, children=(e_app,), ty=Ty.INT))} ≤ "
                    f"{self.render(Expr('len', Sort.INT, children=(src_var,), ty=Ty.INT))})"
                )
                lines.append(f"unfolding {e_name}")
                if self.ctx.holes:
                    lines.append(
                        f"{lenle_name} [] {' '.join(cap_binders)} = ?{lenle_name}_base".rstrip()
                    )
                    lines.append(
                        f"{lenle_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = ?{lenle_name}_step".rstrip()
                    )
                else:
                    step = (
                        f"first_of (omega ({lin}, elements, lengths, {lenle_ih}), "
                        f"grind ({lin}, elements, lengths, {lenle_ih})"
                        f"{_grind_budget([sh])})"
                    )
                    lines.append(
                        f"{lenle_name} [] {' '.join(cap_binders)} = omega ({lin})".rstrip()
                    )
                    lines.append(
                        f"{lenle_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {step}".rstrip()
                    )
                lines.append("")

            # `∀ i < len (E ys). P(E[i])` for a `cond`-filtered
            # element-append (`P` = the guard as a proposition): the
            # pointwise fact sortedness arguments need. The cascade
            # cannot prove it — the induction step's IH is `∀`-typed and
            # neither `omega` nor `grind` instantiates it — so it is
            # emitted only under `--holes` as a named `?` fill target.
            if elems_name and self.ctx.holes:
                g = _filter_guard(sh)
                i_key = "i"
                i_name = sanitize(i_key, self._binder_taken() | {elems_name})
                payload = Expr(
                    "getor", h.elem_ty.sort,
                    children=(
                        e_app,
                        Expr("var", Sort.INT, value=i_key),
                        dead_expr(h.elem_ty),
                    ),
                    ty=h.elem_ty,
                )
                elems_goal = Expr.forall(
                    i_key,
                    Expr.const(0),
                    Expr("len", Sort.INT, children=(e_app,), ty=Ty.INT),
                    _subst_var(_bool_prop(g, True), LOOP_ELEM, payload),
                )
                h1 = sanitize("h1", self._binder_taken() | {i_name})
                h2 = sanitize("h2", self._binder_taken() | {i_name, h1})
                lines.append(
                    f"{elems_name} : ({src} : {list_ty}) → {cap_tele}"
                    f"{self.render(elems_goal)}"
                )
                lines.append(f"unfolding {e_name}")
                binders_i = " ".join([*cap_binders, i_name, h1, h2])
                lines.append(
                    f"{elems_name} [] {binders_i} = ?{elems_name}_base".rstrip()
                )
                lines.append(
                    f"{elems_name} ({x} ∷ {rest}) {binders_i} = ?{elems_name}_step".rstrip()
                )
                lines.append("")

        # fold functions `F_j` — one per `"fold"` acc — with the `≡
        # foldl` characterization `F_j_fold` (`?`s under `--holes`). The
        # ∷ clause mirrors the helper's: `F (x ∷ rest) c… a = F rest c…
        # σ`, and the characterization's step is its own IH since
        # `foldl g a (x ∷ rest) = foldl g (g a x) rest` — `g a x` being
        # exactly σ.
        for j, f_name in fold_names.items():
            ty = h.acc_tys[j]
            sigma_s = self.render(h.deltas[j])
            sigma_arg = self._app_args((h.deltas[j],))
            f_binders = " ".join([*cap_binders, acc_binders[j]])
            sig = " → ".join(
                [list_ty, *(self._ty(t) for _, t in h.caps), self._ty(ty), self._ty(ty)]
            )
            lines.append(f"{f_name} : {sig}")
            lines.append(f"{f_name} [] {f_binders} = {acc_binders[j]}".rstrip())
            lines.append(
                f"{f_name} ({x} ∷ {rest}) {f_binders} = "
                f"{f_name} {rest} {' '.join([*cap_binders, sigma_arg])}".rstrip()
            )
            lines.append("")

            char_name = fold_char_names[j]
            self.ctx.use("foldl")
            self.ctx.use("refl")
            self.ctx.use("◌≡◌")
            step_fn = f"(λ {acc_binders[j]} {x}. {sigma_s})"
            f_app = f"{f_name} {src} {f_binders}"
            lines.append(
                f"{char_name} : ({src} : {list_ty}) → {cap_tele}"
                f"({acc_binders[j]} : {self._ty(ty)}) → "
                f"({f_app} ≡ foldl {step_fn} {acc_binders[j]} {src})"
            )
            lines.append(f"unfolding {f_name}")
            if self.ctx.holes:
                lines.append(
                    f"{char_name} [] {f_binders} = ?{char_name}_base".rstrip()
                )
                lines.append(
                    f"{char_name} ({x} ∷ {rest}) {f_binders} = ?{char_name}_step".rstrip()
                )
            else:
                char_ih = (
                    f"{char_name} {rest} {' '.join([*cap_binders, sigma_arg])}"
                ).rstrip()
                lines.append(f"{char_name} [] {f_binders} = refl".rstrip())
                lines.append(
                    f"{char_name} ({x} ∷ {rest}) {f_binders} = {char_ih}".rstrip()
                )
            lines.append("")

        # `Σ_j len (E_j ys c…) ≡ len ys` — one decl per complementary
        # family of `ite`-filtered shadows; the guards' truth vectors
        # over the three order states `(a<b, a≡b, b<a)` sum to one, so
        # `grind`'s `cond` splits close each step after `of_nat-add`
        # reassociates the sum.
        for fam in lensum_families:
            terms = [
                self.render(
                    Expr(
                        "len", Sort.INT,
                        children=(
                            Expr(
                                "shadowcall", Sort.LIST,
                                value=(hid, j),
                                children=(src_var, *cap_vars),
                                ty=self.ctx.loop_helpers[hid].acc_tys[j],
                            ),
                        ),
                        ty=Ty.INT,
                    )
                )
                for hid, j in fam.members
            ]
            sum_s = terms[0]
            for t in terms[1:]:
                sum_s = f"({sum_s} + {t})"
            lines.append(
                f"{fam.name} : ({src} : {list_ty}) → {cap_tele}"
                f"({sum_s} ≡ {self.render(Expr('len', Sort.INT, children=(src_var,), ty=Ty.INT))})"
            )
            lines.append(
                f"unfolding {' '.join(self.ctx.shadow_names[m] for m in fam.members)}"
            )
            lensum_ih = f"{fam.name} {rest} {' '.join(cap_binders)}".rstrip()
            if self.ctx.holes:
                lines.append(
                    f"{fam.name} [] {' '.join(cap_binders)} = ?{fam.name}_base".rstrip()
                )
                lines.append(
                    f"{fam.name} ({x} ∷ {rest}) {' '.join(cap_binders)} = ?{fam.name}_step".rstrip()
                )
            else:
                self.ctx.use("of_nat-add")
                deltas = [
                    s
                    for hid, j in fam.members
                    if (s := self.ctx.loop_helpers[hid].shadows[j]) is not None
                ]
                step = (
                    f"first_of (omega ({lin}, elements, lengths, of_nat-add, {lensum_ih}), "
                    f"grind ({lin}, elements, lengths, of_nat-add, {lensum_ih})"
                    f"{_grind_budget(deltas)})"
                )
                lines.append(
                    f"{fam.name} [] {' '.join(cap_binders)} = omega ({lin})".rstrip()
                )
                lines.append(
                    f"{fam.name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {step}".rstrip()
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
        lines.append(
            f"unfolding {' '.join([antt_name, *shadow_names.values(), *fold_names.values()])}"
        )
        holes = self.ctx.holes
        if holes:
            lines.append(f"{spec_name} [] {binders} = ?{spec_name}_base".rstrip())
            lines.append(
                f"{spec_name} ({x} ∷ {rest}) {binders} = ?{spec_name}_step".rstrip()
            )
        else:
            ih = f"{spec_name} {rest} {' '.join([*cap_binders, step_args])}".rstrip()
            base_ps, step_ps = [], []
            for j in range(len(h.accs)):
                if h.acc_ops[j] == "fold":
                    # `L` and `F_j` step by the same σ — base is `a ≡ a`
                    # and the step is exactly the IH (its `.j` component
                    # for a tuple result).
                    base_ps.append("refl")
                    step_ps.append(
                        ih if len(h.accs) == 1 else f"({ih}).{j}"
                    )
                elif h.acc_tys[j].listish:
                    base_ps.append(f"sym (append-nil {acc_binders[j]})")
                    deltas = [s for s in (h.shadows[j],) if s is not None]
                    step_ps.append(
                        f"grind (append_assoc"
                        + (", " + ", ".join(entries) if entries else "")
                        + f", {ih}){_grind_budget(deltas)}"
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
        ctx.workers = {}
        ctx.worker_specs = {}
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
            def _pres_cascade() -> str:
                trees = [h.invariant, c_prop, i_step]
                sets = self._arith_args(trees, [])
                lst = f"({', '.join(sets)})"
                return (
                    f"first_of (omega {lst}, "
                    f"grind {lst}{_grind_budget(trees)})"
                )

            proof = self._solver_spec_proof(
                [i_step],
                self._solver_facts([h.invariant, c_prop], [h1, h2]),
                _pres_cascade,
            )
            lines.append(
                f"{pres_name} {binders} {h1} {h2} = {proof}".rstrip()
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
            def _dec_cascade() -> str:
                trees = [h.invariant, c_prop, h.measure, m_step, dec_goal]
                sets = self._arith_args(trees, [])
                lst = f"({', '.join(sets)})"
                return (
                    f"first_of (omega {lst}, "
                    f"grind {lst}{_grind_budget(trees)})"
                )

            proof = self._solver_spec_proof(
                [dec_goal],
                self._solver_facts([h.invariant, c_prop], [h1, h2]),
                _dec_cascade,
            )
            lines.append(
                f"{dec_name} {binders} {h1} {h2} = {proof}".rstrip()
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
            spec_trees = [h.invariant, c_prop, not_c_prop, h.measure, m_step, post]
            sets = self._arith_args(
                spec_trees, [h.measure, m_step],
            ) + [dec_app, pres_app]
            budget = _grind_budget(spec_trees)
            lines.append(
                f"{spec_name} zero {binders} = "
                f"first_of (omega ({', '.join(sets)}), "
                f"grind ({', '.join(sets)}){budget})".rstrip()
            )
            step_sets = [*sets, ih]
            lines.append(
                f"{spec_name} (suc {fuel_name}) {binders} = "
                f"first_of (omega ({', '.join(step_sets)}), "
                f"grind ({', '.join(step_sets)}){budget})".rstrip()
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
        ctx.workers = {fn.ref: worker_name}
        ctx.worker_specs = {fn.ref: worker_spec_name}
        ctx.fuel_name = ""

        lines: list[str] = []
        if fn.loc:
            lines.append(
                f"-- {_module_file(fn.module)}:{fn.loc.line} `{fn.name}` "
                f"(recursive, decreases {fn.decreases.kind})"
            )
        binders = " ".join(param_names[p.name] for p in fn.params)
        dead = _deadify(fn.body, {fn.ref: fn.return_ty})
        sites = _group_call_paths(fn.body, frozenset((fn.ref,)))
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
        lines.extend(self._wrapper(fn, antt_name, worker_name, param_names))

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
        unfold_names = [worker_name, *self._loop_unfolds(fn)]
        if any(
            _expr_has_kind(t, "isnone")
            for t in (fn.body, *fn.requires, *fn.ensures)
        ):
            unfold_names.append("Option-elim")
            ctx.use("Option-elim")
        unfold_names.extend(self._spec_unfolds(fn))
        lines.append(f"unfolding {' '.join(unfold_names)}")
        taken = set(param_names.values()) | {fuel_name} | set(ctx.antt_names.values()) | set(ctx.quals)
        zero_proof = self._worker_proof(
            fn, dead, fuel_name, taken, f"{worker_spec_name}_base"
        )
        lines.append(f"{worker_spec_name} zero {binders} = {zero_proof}".rstrip())
        suc_proof = self._worker_proof(
            fn, fn.body, fuel_name, taken, f"{worker_spec_name}_step"
        )
        lines.append(
            f"{worker_spec_name} (suc {fuel_name}) {binders} = {suc_proof}".rstrip()
        )
        lines.append("")

        # public spec: the caller-facing contract, discharged by applying
        # the worker spec at the actual fuel `up m` — `f_rec` stays opaque.
        ctx.fn_name = antt_name
        ctx.fuel_name = ""
        lines.extend(
            self._pub_spec(fn, antt_name, spec_name, worker_spec_name, param_names)
        )

        # size obligations — after `f`/`f_spec` since instantiated measures
        # and path conditions may mention self-calls, rendered via the
        # public `f`.
        for i, (site, path) in enumerate(sites):
            lines.append(self._size_decl(fn, fn, size_names[i], site, path, param_names))
        return "\n".join(lines)

    def _wrapper(
        self,
        fn: Function,
        antt_name: str,
        worker_name: str,
        param_names: dict[str, str],
    ) -> list[str]:
        """`pub f : T… → R` / `f p = f_rec (up m) p` — the public entry
        that seeds the shared fuel with the measure's ℕ-part."""
        ctx = self.ctx
        assert ctx is not None
        m = fn.decreases
        assert m is not None
        binders = " ".join(param_names[p.name] for p in fn.params)
        sig = " → ".join(
            [*(self._ty(p.ty) for p in fn.params), self._ty(fn.return_ty)]
        )
        fuel_arg = Expr("tonat", Sort.NAT, children=(m,))
        arg_exprs = (fuel_arg, *(Expr.var(p.name, p.ty) for p in fn.params))
        return [
            f"pub {antt_name} : {sig}",
            f"{antt_name} {binders} = {worker_name} {self._app_args(arg_exprs)}".rstrip(),
            "",
        ]

    def _pub_spec(
        self,
        fn: Function,
        antt_name: str,
        spec_name: str,
        worker_spec_name: str,
        param_names: dict[str, str],
    ) -> list[str]:
        """`pub f_spec`: the caller-facing contract, discharged by
        applying the member's worker spec at the actual fuel `up m` —
        `f_rec` stays opaque."""
        ctx = self.ctx
        assert ctx is not None
        m = fn.decreases
        assert m is not None
        binders = " ".join(param_names[p.name] for p in fn.params)
        lines: list[str] = []
        telescope = [f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params]
        for r in fn.requires:
            telescope.append(f"({self.render(r)})")
        lines.append(f"pub {spec_name} : {' → '.join([*telescope, self._ensures_goal(fn)])}")
        pub_unfolds = [antt_name, *self._spec_unfolds(fn)]
        lines.append(f"unfolding {' '.join(pub_unfolds)}")
        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(ctx.antt_names.values()) | set(ctx.quals)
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
                f"first_of (omega {lst}, "
                f"grind {lst}{_grind_budget(trees)})".rstrip()
            )
        lines.append("")
        return lines

    def render_mutual_group(
        self,
        fns: list[Function],
        antt_names: dict[str, str],
        spec_names: dict[str, str],
        worker_names: dict[str, str],
        worker_spec_names: dict[str, str],
        size_names: dict[str, list[str]],
        param_names: dict[str, dict[str, str]],
        fuel_names: dict[str, str],
    ) -> str:
        """A mutual-recursion group (a call-graph SCC of size ≥ 2): one
        shared-fuel encoding over AnTT `mutual` blocks.

        AnTT termination-checks `mutual` clauses: a mutual call may only
        pass a fuel variable bound by the clause's own `suc` pattern, so
        every cross-call consumes exactly one unit of the caller's fuel
        — the shared fuel `up m` bounds the call depth iff every member's
        (scalar) measure strictly decreases at every group call site.
        Lexicographic measures can't be encoded here — each member
        carries its own int `decreases` (explicit or the first-`int`-param
        default) and each site obligates the *callee's* measure below the
        *caller's*:

        ```antt
        mutual
          f_rec : ℕ → T_f → R_f          -- g's fuel is the same binder k
          f_rec zero x = <body, group calls ↦ dead consts>
          f_rec (suc k) x = <body, call g a ↦ g_rec k a>
          g_rec : ℕ → T_g → R_g
          …

        mutual
          unfolding f_rec g_rec …        -- one line, block-wide
          f_rec_spec : (k : ℕ) → (x : T_f)… → up m_f ≤ₙ k → req_f → ens_f[f_rec k x/result]
          f_rec_spec (suc k) x = first_of (…, g_rec_spec k a)   -- sibling IHs
          g_rec_spec : …

        f : T_f → R_f                    -- public wrappers + specs + size
        f x = f_rec (up m_f) x           -- decls, per member, like the
        pub f_spec …                     -- single-function encoding
        f_size_i : … → m_g(args') < m_f
        ```
        """
        ctx = self.ctx
        assert ctx is not None
        group = frozenset(fn.ref for fn in fns)
        ret_tys = {fn.ref: fn.return_ty for fn in fns}
        ctx.workers = {fn.ref: worker_names[fn.name] for fn in fns}
        ctx.worker_specs = {fn.ref: worker_spec_names[fn.name] for fn in fns}
        ctx.use("ℕ")
        ctx.use("zero")
        ctx.use("suc")
        ctx.use("◌≤ₙ◌")

        lines: list[str] = []
        first = fns[0]
        if first.loc:
            cycle = " → ".join([*(fn.name for fn in fns), first.name])
            lines.append(
                f"-- {_module_file(first.module)}:{first.loc.line} "
                f"mutual recursion: {cycle}"
            )

        # workers — one `mutual` block; each member's calls into the
        # group pass the clause's own fuel binder to the callee's worker.
        lines.append("mutual")
        for fn in fns:
            worker = worker_names[fn.name]
            pn = param_names[fn.name]
            ctx.fn_name = worker
            ctx.param_names = pn
            ctx.result_args = " ".join(pn.values())
            ctx.fuel_name = ""
            binders = " ".join(pn[p.name] for p in fn.params)
            dead = _deadify(fn.body, ret_tys)
            sig_tys = [
                "ℕ",
                *(self._ty(p.ty) for p in fn.params),
                self._ty(fn.return_ty),
            ]
            lines.append(f"  {worker} : {' → '.join(sig_tys)}")
            lines.append(
                f"  {worker} zero {binders} = {self.render(dead)}".rstrip()
            )
            fuel = fuel_names[fn.name]
            ctx.fuel_name = fuel
            lines.append(
                f"  {worker} (suc {fuel}) {binders} = {self.render(fn.body)}".rstrip()
            )
            lines.append("")

        # worker specs — a second `mutual` block whose single `unfolding`
        # line covers every member's needs (the block unfolds as a whole).
        unfold_names: list[str] = [worker_names[fn.name] for fn in fns]
        for fn in fns:
            unfold_names.extend(self._loop_unfolds(fn))
            if any(
                _expr_has_kind(t, "isnone")
                for t in (fn.body, *fn.requires, *fn.ensures)
            ):
                unfold_names.append("Option-elim")
                ctx.use("Option-elim")
            unfold_names.extend(self._spec_unfolds(fn))
        lines.append("mutual")
        lines.append(f"  unfolding {' '.join(dict.fromkeys(unfold_names))}")
        for fn in fns:
            m = fn.decreases
            assert m is not None and m.sort is Sort.INT
            worker = worker_names[fn.name]
            wspec = worker_spec_names[fn.name]
            fuel = fuel_names[fn.name]
            pn = param_names[fn.name]
            ctx.fn_name = worker
            ctx.param_names = pn
            ctx.result_args = " ".join(pn.values())
            ctx.fuel_name = fuel
            binders = " ".join(pn[p.name] for p in fn.params)
            fuel_prem = f"({self.render(Expr('tonat', Sort.NAT, children=(m,)))} ≤ₙ {fuel})"
            spec_goal = " → ".join(
                [
                    fuel_prem,
                    *(f"({self.render(r)})" for r in fn.requires),
                    f"({self._ensures_goal(fn)})",
                ]
            )
            telescope = [
                f"({fuel} : ℕ)",
                *(f"({pn[p.name]} : {self._ty(p.ty)})" for p in fn.params),
            ]
            lines.append(f"  {wspec} : {' → '.join(telescope)} → {spec_goal}")
            taken = (
                set(pn.values())
                | {fuel}
                | set(ctx.antt_names.values())
                | set(ctx.quals)
            )
            taken |= set(ctx.workers.values()) | set(ctx.worker_specs.values())
            dead = _deadify(fn.body, ret_tys)
            zero_proof = self._worker_proof(
                fn, dead, fuel, taken, f"{wspec}_base"
            )
            lines.append(
                f"  {wspec} zero {binders} = {zero_proof}".rstrip()
            )
            suc_proof = self._worker_proof(
                fn, fn.body, fuel, taken, f"{wspec}_step"
            )
            lines.append(
                f"  {wspec} (suc {fuel}) {binders} = {suc_proof}".rstrip()
            )
            lines.append("")

        # public wrappers + specs + per-site size decls, per member —
        # after the mutual blocks since measures/path conditions may
        # mention group calls, rendered via the public members.
        ctx.fuel_name = ""
        for fn in fns:
            worker = worker_names[fn.name]
            wspec = worker_spec_names[fn.name]
            pn = param_names[fn.name]
            ctx.fn_name = antt_names[fn.name]
            ctx.param_names = pn
            ctx.result_args = " ".join(pn.values())
            lines.extend(self._wrapper(fn, antt_names[fn.name], worker, pn))
            lines.extend(
                self._pub_spec(
                    fn, antt_names[fn.name], spec_names[fn.name], wspec, pn
                )
            )
            sites = _group_call_paths(fn.body, group)
            for i, (site, path) in enumerate(sites):
                callee = ctx.module_fns[site.value]  # type: ignore[index]
                lines.append(
                    self._size_decl(fn, callee, size_names[fn.name][i], site, path, pn)
                )
        ctx.workers = {}
        ctx.worker_specs = {}
        return "\n".join(lines)

    def _size_decl(
        self,
        fn: Function,
        callee: Function,
        size_name: str,
        site: Expr,
        path: tuple[tuple[Expr, bool], ...],
        param_names: dict[str, str],
    ) -> str:
        """One `f_size` decl: under `fn`'s `requires` and the `ite` path
        conditions leading to `site`, the *callee's* measure at the call
        arguments is strictly below `fn`'s measure at its parameters
        (`m' < m`). For a self-call `callee is fn`; in a mutual group it
        is whichever member the site calls."""
        assert self.ctx is not None
        m = fn.decreases
        m_c = callee.decreases
        assert m is not None and m_c is not None
        pmap = {p.name: a for p, a in zip(callee.params, site.children)}
        m_inst = _subst_contract(m_c, pmap, site)
        goal = Expr("cmp", Sort.PROP, value="<", children=(m_inst, m))
        props = [_bool_prop(c, pol) for c, pol in path]

        lines: list[str] = []
        loc = f" at {_module_file(fn.module)}:{site.loc.line}" if site.loc else ""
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
        taken = set(clause_args) | set(self.ctx.antt_names.values()) | set(self.ctx.quals)
        for _ in range(len(fn.requires) + len(path)):
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        if self.ctx.holes:
            lines.append(f"{size_name} {' '.join(clause_args)} = ?{size_name}".rstrip())
        else:
            def _size_cascade() -> str:
                trees = [m_inst, m, *props, *fn.requires]
                sets = self._arith_args(trees, [], [m_inst, m])
                lst = f"({', '.join(sets)})"
                return (
                    f"first_of (omega {lst}, "
                    f"grind {lst}{_grind_budget(trees)})"
                )

            proof = self._solver_spec_proof(
                [goal],
                self._solver_facts(
                    [*fn.requires, *props], clause_args[len(fn.params):]
                ),
                _size_cascade,
            )
            lines.append(
                f"{size_name} {' '.join(clause_args)} = {proof}".rstrip()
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
        ctx.workers = {}
        ctx.worker_specs = {}
        ctx.fuel_name = ""
        goal = _bool_prop(cond, True)
        props = [_bool_prop(c, pol) for c, pol in path]

        lines: list[str] = []
        loc = f" at {_module_file(fn.module)}:{cond.loc.line}" if cond.loc else ""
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
        taken = set(clause_args) | set(ctx.antt_names.values()) | set(ctx.quals)
        # the condition and the path tests may call contracted functions —
        # instantiate their contracts as tactic entries / en-lets so the
        # obligation discharges against callee specs (self-calls included:
        # they instantiate the public spec, like `f_size` decls do).
        instantiated: list[
            tuple[
                Function,
                Expr,
                tuple[tuple[Expr, bool], ...],
                list[Expr],
                list[Expr],
            ]
        ] = []
        loop_lets: list[str] = []
        loop_goal_exprs: list[Expr] = []
        for t in (cond, *(c for c, _ in path)):
            inst, llets, lgexprs, lfacts = self._collect_sites(t, None, taken)
            instantiated += inst
            loop_lets += llets
            loop_goal_exprs += lgexprs
        unfolds = _ext_decls(
            *fn.requires,
            *(r for _, _, _, reqs, ens in instantiated for r in (*reqs, *ens)),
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
                f"{ctx.qual(callee.module, ctx.spec_names[callee.ref])} "
                f"{self._app_args(site.children)}".rstrip()
                for callee, site, _, _, _ in instantiated
            ]
            trees = [goal, *props, *fn.requires] + loop_goal_exprs
            for _, _, _, reqs, ens in instantiated:
                trees += reqs + ens
            def _assert_cascade() -> str:
                sets = (
                    self._arith_args(trees, [], [goal, *props]) + entries
                )
                lst = f"({', '.join(sets)})"
                return (
                    f"first_of (omega {lst}, "
                    f"grind {lst}{_grind_budget(trees)})"
                )

            if instantiated or loop_lets:
                # let-bound `en` facts are out of reach for `reify`.
                final = _assert_cascade()
            else:
                final = self._solver_spec_proof(
                    [goal],
                    self._solver_facts(
                        [*fn.requires, *props], clause_args[len(fn.params):]
                    ),
                    _assert_cascade,
                )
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
        fuel_name: str,
        taken: set[str],
        hole: str,
    ) -> str:
        """Proof term for one `f_rec_spec` clause: one IH entry
        `<member>_rec_spec <fuel> <args'>` per call site into the group
        (self-sites of a single recursive fn — `worker_specs[fn.ref]` —
        or every member's sites of a mutual group) and one unapplied
        `callee_spec <args'>` entry per other call site — both are
        implication-shaped hypotheses the goal's tactics fire under the
        in-goal requires/fuel premises (unlike `render_function`'s spec,
        a clause proof can't `let rq` — the function's requires aren't
        binders here). Loop-helper en-lets are unconditional equations and
        stay lets. The `zero` clause's body is deadified — no group sites."""
        assert self.ctx is not None
        ctx = self.ctx
        m = fn.decreases
        assert m is not None
        ctx.fuel_name = fuel_name
        group = frozenset(ctx.workers)
        sites = [s for s, _ in _group_call_paths(clause_body, group)]
        ihs = [
            (
                f"{ctx.worker_specs[s.value]} {fuel_name} "  # type: ignore[index]
                f"{self._app_args(s.children)}"
            ).rstrip()
            for s in sites
        ]
        measures = [m]
        for s in sites:
            callee = ctx.module_fns[s.value]  # type: ignore[index]
            m_c = callee.decreases
            assert m_c is not None
            pmap = {p.name: a for p, a in zip(callee.params, s.children)}
            measures.append(_subst_contract(m_c, pmap, s))
        contract_trees = [*fn.requires, *fn.ensures]
        sum_lets = any(
            _expr_has_kind(t, "lfold")
            for t in [*contract_trees, *self._spec_bodies(contract_trees)]
        )
        instantiated, loop_lets, loop_goal_exprs, _lfacts = self._collect_sites(
            clause_body, group, taken, sum_lets
        )
        entries = [
            f"{self.ctx.qual(callee.module, self.ctx.spec_names[callee.ref])} "
            f"{self._app_args(site.children)}".rstrip()
            for callee, site, _, _, _ in instantiated
        ]
        trees = [clause_body, *fn.requires, *fn.ensures, *measures] + loop_goal_exprs
        for _, _, _, reqs, ens in instantiated:
            trees += reqs + ens
        sets = self._arith_args(trees, measures) + ihs + entries
        if self.ctx.holes:
            return f"?{hole}"
        lst = f"({', '.join(sets)})"
        final = f"first_of (omega {lst}, grind {lst}{_grind_budget(trees)})"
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

    # -- solver channel ---------------------------------------------------
    #
    # Contract conjuncts carrying a nonlinear int product (`a*b`, both
    # sides non-literal) or power (`x**k`) are discharged by the bundled
    # `solver` lib instead of the cascade — `first_of` cannot hold solver
    # calls, so the spec proof becomes a per-conjunct tuple mirroring the
    # goal's `×` structure (right-nested, `infixr 2`). `ring` closes bare
    # `≡` identities; `nlinarith` (a superset of `linarith`) closes
    # order/≠/fact-using ≡ goals with the readable requires binders
    # listed after `over ℤ_linear`. Everything else keeps
    # `first_of (omega (…), grind (…), search positive)` — `search
    # positive` being the only solver entry `first_of` admits, and free
    # here since the module already imports `solver.OrderLaws`.

    def _solver_op(self, e: Expr, body: Expr | None = None) -> str | None:
        """"eq" for a solver-callable `≡` conjunct, "ord" for an order or
        negated one — else None (keeps the cascade). `specref` leaves are
        chased to their abbrev body: an `abbrev` is transparent, so
        `reify` reads the spec's statement, not its name. A `result` leaf
        also triggers through `body` — `unfolding f` exposes it to
        `reify` — but only for a solver-safe body: `ite`/`call`/
        `loopcall`/`shadowcall` hide the case splits and callee facts
        that make the cascade the better proof there."""
        leaf = _prop_leaf(e, self.ctx.spec_bodies)  # type: ignore[union-attr]
        target = leaf
        negated = False
        if leaf.kind == "pnot" and len(leaf.children) == 1:
            negated = True
            target = _prop_leaf(leaf.children[0], self.ctx.spec_bodies)  # type: ignore[union-attr]
        if not _int_cmp(target):
            return None
        nonlinear = _has_nonlinear_int(target)
        if (
            not nonlinear
            and body is not None
            and _expr_has_kind(target, "result")
            and _has_nonlinear_int(body)
            and not _expr_has_kind(body, "ite")
            and not _expr_has_kind(body, "call")
            and not _expr_has_kind(body, "loopcall")
            and not _expr_has_kind(body, "shadowcall")
        ):
            nonlinear = True
        if not nonlinear:
            return None
        if negated:
            return "ord"
        return "eq" if leaf.value == "==" else "ord"

    def _solver_readable(self, e: Expr) -> bool:
        """Whether `reify` reads this prop as a solver fact: an int
        comparison, possibly `¬`-negated (`×`/`⊎`/`↔`/`∀`/Bool-coerced
        hypotheses are not read — they are simply not listed)."""
        leaf = _prop_leaf(e, self.ctx.spec_bodies)  # type: ignore[union-attr]
        if leaf.kind == "pnot" and len(leaf.children) == 1:
            leaf = _prop_leaf(leaf.children[0], self.ctx.spec_bodies)  # type: ignore[union-attr]
        return _int_cmp(leaf)

    def _solver_facts(self, requires: list[Expr], binders: list[str]) -> list[str]:
        """Fact terms for `over ℤ_linear & …`: the requires/path binders
        `reify` can read, flattened over `×` — `(h : A × B × C)`
        contributes `h.0`, `h.1.0`, `h.1.1`."""
        facts: list[str] = []
        for r, h in zip(requires, binders):
            for leaf, suffix in _prop_conjuncts(r):
                if self._solver_readable(leaf):
                    facts.append(h + suffix)
        return facts

    def _solver_call(self, op: str, facts: list[str]) -> str:
        """`ring (reify atoms) tt` for a bare `≡` conjunct; otherwise
        `nlinarith (over ℤ_linear & …) (reify atoms) found tt` — needed
        for `≡` goals that consume requires facts too (`ring` reads none)."""
        ctx = self.ctx
        assert ctx is not None
        if op == "eq" and not facts:
            ctx.use_ext("solver.Ring", "ring")
            ctx.use_ext("solver.Ring", "atoms")
            ctx.use_ext(ctx.solver_mod, "ℤ_setting")
            return "ring (reify atoms) tt"
        for n in ("nlinarith", "over", "found"):
            ctx.use_ext("solver.Linarith", n)
        ctx.use_ext("solver.Ring", "atoms")
        ctx.use_ext(ctx.solver_mod, "ℤ_linear")
        if facts:
            ctx.use_ext("solver.Linarith", "◌&◌")
        fs = "".join(f" & {f}" for f in facts)
        return f"nlinarith (over ℤ_linear{fs}) (reify atoms) found tt"

    def _use_search_ruleset(self, name: str) -> None:
        """Import a `solver.OrderLaws` ruleset instantiated at `ℤ_ordered`
        (`positive`/`monotone` — the `search` calls `first_of` admits)."""
        ctx = self.ctx
        assert ctx is not None
        ctx.use_ext(ctx.solver_mod, "ℤ_ordered")
        ctx.use_ext("solver.OrderLaws ℤ_ordered", name)

    # -- rational solver channel ------------------------------------------
    #
    # `rle`/`rlt`/`≡`-shaped conjuncts over ℚ are discharged by the
    # bundled `reals` linear solver:
    #
    #   with ℚ_algebra [atoms] λ ρ e0 e1 ….
    #       f_{m-1} ▸ … ▸ f_0 ▸ rw (e0, e1, …)
    #           (simp (reify, fold-// ρ, of_int-of_nat, …) λ q0 … q_{m-1}.
    #              <lin/decide/refute/to_≡ …>)
    #
    # Every ℚ-sorted subterm `reify` can't read — a variable, `of_int`/
    # `fraction` of a nonliteral, `.f`/`.j` of an opaque head, `call`,
    # `ite`, `oget`, `/`, `**` … — is listed as a `with` atom `x_i ≡ eval
    # ρ (var i)`; `rw` rewrites each occurrence in the goal AND in the
    # ▸-fed fact domains, so `(f args).balance` written the same way in
    # an instantiated callee `ensures` shares the atom.
    #
    # Atom order matters: `rw` searches what the goal computes to — a
    # `.balance` of a call computes through the callee's record literal —
    # so `s.balance` occurs inside `(withdraw s a).balance`'s expansion.
    # The containing atom must be rewritten first or the inner rewrite
    # erases the outer's occurrence.

    def _spec_leaf_inst(self, e: Expr) -> Expr:
        """`specref`-chase like `_prop_leaf`, but instantiating the
        abbrev's params at the node's args — atoms live at the applied
        text (`solvent w` is `0 ≤ w.balance`, not `0 ≤ acc.balance`)."""
        seen: set[CalleeRef] = set()
        while e.kind == "specref":
            ref = e.value
            assert isinstance(ref, CalleeRef)
            if ref in seen:
                return e
            seen.add(ref)
            decl = self.ctx.spec_bodies.get(ref)  # type: ignore[union-attr]
            if decl is None:
                return e
            pmap = {p.name: a for p, a in zip(decl.params, e.children)}
            e = _subst_contract(decl.body, pmap, e)
        return e

    def _rat_leaf(self, e: Expr) -> "tuple[str, tuple[Expr, Expr]] | None":
        """The ℚ-comparison shape of a prop leaf — "le"/"lt"/"eq" and
        their `¬`-/`¬¬`-prefixed forms ("nle", "nlt", "neq", "nnle",
        "nneq") — else None (not a ℚ `cmp`). Returns (shape, (l, r))."""
        e = self._spec_leaf_inst(e)
        negs = 0
        while e.kind == "pnot" and len(e.children) == 1:
            negs += 1
            e = self._spec_leaf_inst(e.children[0])
        if e.kind != "cmp" or len(e.children) != 2:
            return None
        if e.children[0].sort is not Sort.RAT:
            return None
        # An `lfold` (`pa.sum`) renders as `foldr`/`foldl` — a library
        # def that computes to its recursor unfolding, so the term never
        # occurs in what the goal computes to and `rw` refuses it as a
        # `with` atom.  Such leaves (and feed props carrying them) stay
        # on the cascade, where `grind`'s congruence closes them from
        # the `let`-bound characterization facts.
        if _expr_has_kind(e, "lfold"):
            return None
        op = str(e.value)
        if op in ("<=", ">="):
            shape = "le"
        elif op in ("<", ">"):
            shape = "lt"
        elif op == "==":
            shape = "eq"
        else:
            shape = "neq"  # `!=` renders `¬ ≡` — a negated atom
        if negs == 1:
            shape = {"le": "nle", "lt": "nlt", "eq": "neq", "neq": "nneq"}[shape]
        elif negs == 2:
            shape = {"le": "nnle", "eq": "nneq"}.get(shape)
            if shape is None:
                return None
        elif negs > 2:
            return None
        # A literal `x ≡ x` (or its `¬`-forms) rewrites both sides to the
        # same `var i` — a normal form `reify`/`simp` have no list entry
        # for.  The cascade closes it by congruence instead.
        if shape in ("eq", "neq", "nneq") and _expr_eq(
            e.children[0], e.children[1]
        ):
            return None
        return shape, (e.children[0], e.children[1])

    def _rat_residue(self, e: Expr, body: Expr | None) -> Expr:
        """The term a `result`-/`attr`-/`proj`-chain computes to once the
        spec's `unfolding f` fires: `result` becomes the body, `.j`/`.f`
        collapse over tuple/record literals. Calls stay calls — an `en`
        fact names them at this same level (`(g args).balance`)."""
        if e.kind == "result" and body is not None:
            return self._rat_residue(body, body)
        if e.kind == "old":
            return self._rat_residue(e.children[0], body)
        if (
            e.kind == "ite"
            and len(e.children) == 3
            and _expr_eq(e.children[1], e.children[2])
        ):
            return self._rat_residue(e.children[1], body)
        if e.kind in ("attr", "proj"):
            h = self._rat_residue(e.children[0], body)
            if h is e.children[0]:
                return e
            r = (
                Expr.attr(h, str(e.value))
                if e.kind == "attr"
                else Expr.proj(h, int(e.value))
            )
            return self._rat_residue(r, body)
        return e

    def _rat_expand(self, e: Expr, body: Expr | None, depth: int = 0) -> Expr:
        """Deep expansion used only for atom ordering: calls unfold into
        (substituted) bodies so a `s.bal` atom is known to sit inside
        `(withdraw s a).balance`'s expansion — `rw` searches computed
        forms, so the container must rewrite first."""
        if depth > 12:
            return e
        if e.kind == "result" and body is not None:
            return self._rat_expand(body, body, depth + 1)
        if e.kind == "old" and e.children:
            return self._rat_expand(e.children[0], body, depth + 1)
        if e.kind == "call":
            callee = self.ctx.module_fns.get(e.value)  # type: ignore[union-attr]
            if callee is None or callee.recursive or callee.in_group:
                return e
            pmap = {p.name: a for p, a in zip(callee.params, e.children)}
            return self._rat_expand(
                _subst_contract(callee.body, pmap, e), body, depth + 1
            )
        if not e.children:
            return e
        children = tuple(
            self._rat_expand(c, body, depth + 1) for c in e.children
        )
        e = dataclasses.replace(e, children=children)
        if e.kind == "attr":
            return Expr.attr(e.children[0], str(e.value))
        if e.kind == "proj":
            return Expr.proj(e.children[0], int(e.value))
        return e

    def _rat_term_atoms(self, t: Expr, body: Expr | None, out: list[Expr]) -> None:
        """Collect the maximal opaque ℚ-sorted subterms — the `with`
        atoms — of one term position. Arith descends; literals are
        bridged to `lit`s; everything else is an atom at this text."""
        t = self._rat_residue(t, body)
        if t.kind == "var":
            out.append(t)
            return
        if t.kind == "binop" and t.value in ("+", "-", "*"):
            self._rat_term_atoms(t.children[0], body, out)
            self._rat_term_atoms(t.children[1], body, out)
            return
        if t.kind in ("neg", "old"):
            self._rat_term_atoms(t.children[0], body, out)
            return
        if _rat_lit(t):
            return
        out.append(t)

    def _rat_order(self, atoms: list[Expr], body: Expr | None) -> list[Expr]:
        """Emit containers before the atoms inside their expansions."""
        exp = [(a, self._rat_expand(a, body)) for a in atoms]
        remaining = list(exp)
        out: list[Expr] = []
        while remaining:
            emitted = False
            for a, ex in remaining:
                if not any(
                    b is not a and _expr_contains(exb, a)
                    for b, exb in remaining
                ):
                    out.append(a)
                    remaining.remove((a, ex))
                    emitted = True
                    break
            if not emitted:
                out.extend(a for a, _ in remaining)
                break
        return out

    def _rat_feeds(
        self, feed_pool: "list[tuple[str, Expr]]", body: Expr | None
    ) -> "tuple[list[tuple[str, str]], list[list[Expr]]]":
        """(▸-feed text, shape) pairs plus each feed's own atoms, for
        every readable ℚ leaf in the pool — `h : A × B × C` contributes
        `h.0`/`h.1.0`/`h.1.1` like `_solver_facts`. `rle` leaves feed
        raw, `rlt`/`¬rle` through `of_<`, `≡` through `of_≡`; the rest
        are unreadable."""
        feeds: list[tuple[str, str]] = []
        fatoms: list[list[Expr]] = []
        for name, prop in feed_pool:
            for leaf, suffix in _prop_conjuncts(prop):
                sh = self._rat_leaf(leaf)
                if sh is None:
                    continue
                shape, (l, r) = sh
                fshape = {"le": "le", "lt": "lt", "nle": "lt", "eq": "eq"}.get(
                    shape
                )
                if fshape is None:
                    continue
                atoms: list[Expr] = []
                self._rat_term_atoms(l, body, atoms)
                self._rat_term_atoms(r, body, atoms)
                feeds.append((name + suffix, fshape))
                fatoms.append(atoms)
        return feeds, fatoms

    @staticmethod
    def _rat_binders(n: int, base: str, taken: set[str]) -> list[str]:
        """Fresh `e0`/`q0`/`g`-style binder names, avoiding anything in
        scope (a ▸-fed `e0` would otherwise capture the param `e0`)."""
        out: list[str] = []
        i = 0
        while len(out) < n:
            cand = f"{base}{i}"
            i += 1
            if cand not in taken:
                out.append(cand)
        return out

    def _rat_leaf_term(
        self,
        shape: str,
        feeds: "list[tuple[str, str]]",
        qs: list[str],
        denier: str,
    ) -> str:
        """The simp-body proof term for one leaf shape — `lin`/`decide`
        for `≤`, `refute` for `¬(≤)`, `to_≡` for `≡`, `of_≡`/`of_<` on
        the goal's own denial binder for `≠`/`≮`."""
        conv = [
            {"le": "", "lt": "of_< ", "eq": "of_≡ "}[s] + q
            for (_, s), q in zip(feeds, qs)
            if s != "skip"
        ]
        fs = " & ".join(conv)
        lin = (
            f"lin ({fs}) unfold follows in tt"
            if conv
            else "decide unfold follows in tt"
        )
        if shape == "le":
            return lin
        if shape in ("lt", "nle"):
            arg = f"{denier} & {fs}" if conv else denier
            return f"λ {denier}. refute ({arg}) unfold follows in tt"
        if shape == "eq":
            return f"to_≡ ({lin})"
        if shape == "neq":
            arg = f"of_≡ {denier} & {fs}" if conv else f"of_≡ {denier}"
            return f"λ {denier}. refute ({arg}) unfold follows in tt"
        if shape == "nlt":
            arg = f"of_< {denier} & {fs}" if conv else f"of_< {denier}"
            return f"λ {denier}. refute ({arg}) unfold follows in tt"
        if shape == "nnle":
            return f"λ {denier}. {denier} ({lin})"
        assert shape == "nneq"
        return f"λ {denier}. {denier} (to_≡ ({lin}))"

    def _rat_with(
        self,
        atoms: list[Expr],
        feeds: "list[tuple[str, str]]",
        shapes: "list[tuple[str, tuple[Expr, Expr]]]",
        taken: set[str],
    ) -> str:
        """Assemble `with ℚ_algebra [atoms] λ ρ e…. feeds ▸ rw (e…)
        (simp rules λ q…. body)` — or the degenerate `simp`/`▸`-only
        forms when the atom/feed lists are empty."""
        ctx = self.ctx
        assert ctx is not None
        # `simp` at `rw`'s argument position only elaborates when its
        # continuation is a `λ` — and a `λ` needs at least one ▸-fed
        # domain. With no real fact to feed, `of_int-of_nat 0` is a
        # concrete-typed stand-in (`tt` leaves `Unit`'s level free and
        # `◌▸◌` can't infer it).
        feed_items = feeds if feeds else [("of_int-of_nat 0", "skip")]
        nconv = sum(1 for _, s in feed_items if s != "skip")
        shape_set = {s for s, _ in shapes}
        fshape_set = {s for _, s in feed_items}
        lin_names = {"with", "◌▸◌"}
        if nconv >= 2 or (
            nconv >= 1 and shape_set & {"lt", "nle", "neq", "nlt"}
        ):
            lin_names.add("◌&◌")
        if shape_set & {"lt", "nle", "neq", "nlt"}:
            lin_names.add("refute")
        if shape_set & {"eq", "nneq"}:
            lin_names.add("to_≡")
        if "neq" in shape_set or "eq" in fshape_set:
            lin_names.add("of_≡")
        if "nlt" in shape_set or "lt" in fshape_set:
            lin_names.add("of_<")
        if shape_set & {"le", "nnle", "eq", "nneq"}:
            lin_names.add("lin" if nconv else "decide")
        for n in sorted(lin_names):
            ctx.use_ext("reals.Solver.Linear", n)
        ctx.use_ext("reals.Solver.Poly", "follows")
        for n in ("reify", "fold-//"):
            ctx.use_ext("reals.Solver.RatSolve", n)
        ctx.use_ext("reals.Rational.RatLaws", "ℚ_algebra")
        for n in ("of_int-of_nat", "of_int-neg", "fraction-of_nat", "neg-fraction"):
            ctx.use_ext("native.Rat", n)
        ctx.use("[]")
        qs = self._rat_binders(len(feed_items), "q", taken)
        denier = self._rat_binders(1, "g", {*taken, *qs})[0]
        body_term = _right_tuple(
            [
                self._rat_leaf_term(s, feed_items, qs, denier)
                for s, _ in shapes
            ]
        )
        rho = "ρ" if atoms else "[]"
        rules = (
            f"(reify, fold-// {rho}, of_int-of_nat, of_int-neg, "
            "fraction-of_nat, neg-fraction)"
        )
        simp = f"simp {rules} λ {' '.join(qs)}. {body_term}"
        chain = "".join(f"{txt} ▸ " for txt, _ in reversed(feed_items))
        if not atoms:
            return chain + simp
        es = self._rat_binders(len(atoms), "e", {*taken, *qs, denier})
        ctx.use("◌∷◌")
        atom_list = "[ " + ", ".join(self.render(a) for a in atoms) + " ]"
        rwt = f"rw ({', '.join(es)}) ({simp})"
        return (
            f"with ℚ_algebra {atom_list} λ ρ {' '.join(es)}. {chain}{rwt}"
        )

    def _rat_prop_proof(
        self,
        e: Expr,
        feed_pool: "list[tuple[str, Expr]]",
        body: Expr | None,
        taken: set[str],
    ) -> "str | None":
        """`with`-term when every leaf of the prop is a ℚ `cmp` — else
        None (the caller keeps its cascade)."""
        shapes = []
        for leaf, _ in _prop_conjuncts(e):
            sh = self._rat_leaf(leaf)
            if sh is None:
                return None
            shapes.append(sh)
        feeds, fatoms = self._rat_feeds(feed_pool, body)
        goal_atoms: list[Expr] = []
        for _, (l, r) in shapes:
            self._rat_term_atoms(l, body, goal_atoms)
            self._rat_term_atoms(r, body, goal_atoms)
        # Every ▸-fed fact is reified inside the `simp` scope, so *all*
        # atoms it mentions must be `with`-listed: a hypothesis whose
        # atoms straddle the list leaves a half-reified domain that
        # can't type as a `Holds` (the ▸-feed TypeMismatch). `rw`
        # searches the whole applied type — the goal *and* each fed
        # domain — so a kept feed's atoms are found in its own domain;
        # `with` can cover them even when the goal never mentions them.
        # The only unfeedable props are the ones whose atoms the
        # computation erases — their `let`s still feed the cascade.
        keep = [all(map(_rat_stable, al)) for al in fatoms]
        feeds = [f for f, k in zip(feeds, keep) if k]
        atoms = self._rat_order(
            _expr_uniq(
                goal_atoms
                + [a for al, k in zip(fatoms, keep) if k for a in al]
            ),
            body,
        )
        return self._rat_with(atoms, feeds, shapes, taken)

    def _conjunct_proof(
        self,
        e: Expr,
        facts: list[str],
        cascade: str,
        body: Expr | None,
        rfacts: "list[tuple[str, Expr]]" = (),
        taken: "set[str] | None" = None,
        rat_ok: bool = False,
    ) -> str:
        """Proof term for one `×`-conjunct: `all`/`pand` recurse into a
        right-nested tuple matching the goal's `×` shape; a solver
        conjunct gets `ring`/`nlinarith` (ℤ) or a `with ℚ_algebra …`
        term (ℚ, when `rat_ok`); anything else the cascade."""
        if e.kind == "pand" and len(e.children) == 2:
            l = self._conjunct_proof(
                e.children[0], facts, cascade, body, rfacts, taken, rat_ok
            )
            r = self._conjunct_proof(
                e.children[1], facts, cascade, body, rfacts, taken, rat_ok
            )
            return f"({l}, {r})"
        if e.kind == "all":
            if not e.children:
                return "tt"  # `pa.all()` renders `Unit {0}`
            terms = [
                self._conjunct_proof(c, facts, cascade, body, rfacts, taken, rat_ok)
                for c in e.children
            ]
            return _right_tuple(terms)
        if rat_ok:
            p = self._rat_prop_proof(e, rfacts, body, taken or set())
            if p is not None:
                return p
        op = self._solver_op(e, body)
        if op is not None:
            return self._solver_call(op, facts)
        return cascade

    def _solver_spec_proof(
        self,
        clauses: list[Expr],
        facts: list[str],
        cascade: "Callable[[], str]",
        body: Expr | None = None,
        rfacts: "list[tuple[str, Expr]]" = (),
        taken: "set[str] | None" = None,
        rat_ok: bool = False,
        z_ok: bool = True,
    ) -> str:
        """A decl's proof term: `cascade()` unchanged when no conjunct
        triggers the solver channel, else a per-conjunct tuple (solver
        calls where triggered, `cascade()` + `search positive`
        elsewhere). `body` is the function's compiled body — the
        `result` unfolding the solver sees through. `rfacts` is the
        ℚ-channel feed pool: `(binder name, prop)` pairs — requires
        hypotheses plus the `rq`/`en` let-bindings of an instantiated
        callee contract — flattened over `×` and ▸-fed. `z_ok` gates the
        ℤ solver channel: off when `en`/`rq` lets exist, whose facts
        (`of_nat (up …)` spellings, `⊎` premises) `reify` can't read —
        those conjuncts keep the cascade, as before. `cascade` is a
        thunk: building the `first_of` registers its ruleset imports,
        so it is only called when a `first_of` is actually emitted."""
        trig = [
            (rat_ok and self._rat_leaf(l) is not None)
            or (z_ok and self._solver_op(l, body) is not None)
            for e in clauses
            for l, _ in _prop_conjuncts(e)
        ]
        if not any(trig):
            return cascade()
        if all(trig):
            hybrid = ""
        else:
            # mixed goal: `search positive` joins the conjuncts' cascade —
            # only imported when a `first_of` is actually emitted.
            self._use_search_ruleset("positive")
            hybrid = cascade()[:-1] + ", search positive)"
        return _right_tuple(
            [
                self._conjunct_proof(e, facts, hybrid, body, rfacts, taken, rat_ok)
                for e in clauses
            ]
        )

    def _hyp_name(self, taken: set[str]) -> str:
        if "h" not in taken:
            return "h"
        i = 1
        while f"h{i}" in taken:
            i += 1
        return f"h{i}"

    def _proof(
        self, fn: Function, spec_name: str, taken: set[str], req_binders: list[str]
    ) -> str:
        """Proof term: `tt` for empty ensures, else `first_of (omega, grind)`
        — or the solver channel's per-conjunct tuple when a conjunct
        carries a nonlinear int `*`/`**` (`req_binders` are the requires
        hypothesis names, listed as facts after `over ℤ_linear`).

        `omega` is the fast path for linear arithmetic; `grind` adds case
        splits (needed for `cond`/if bodies and Bool tests). Both share the
        `linear` ruleset for ℤ, plus `division` when `/` or `%` appear.

        When the body calls contracted functions the proof is a let-script:
        for each call site (post-order — inner calls first), the callee's
        `requires` instantiated at the call arguments are discharged as `rq`
        subgoals, then `callee_spec args rq…` yields the instantiated
        `ensures` as an `en` hypothesis. Under an `ite` path both take
        implication shape (`P → rq`, `P → en`) — the `while`-site feed —
        so branch-local facts reach the `rq` discharge. Let-bound facts
        are in scope for later tactics, so the final cascade needs no
        explicit arguments — and a callee `requires` that does not follow
        is rejected loudly.

        In holes mode the proof is a named hole `?<spec>` admitted by
        signature under `antt check --allow-holes`; the cascade's imports
        are still recorded so a hand-filled proof can use them.
        """
        contract_trees = [*fn.requires, *fn.ensures]
        sum_lets = any(
            _expr_has_kind(t, "lfold")
            for t in [*contract_trees, *self._spec_bodies(contract_trees)]
        )
        instantiated, loop_lets, loop_goal_exprs, loop_facts = self._collect_sites(
            fn.body, None, taken, sum_lets
        )
        trivial = not fn.ensures or all(
            e.kind == "pconst" and e.value for e in fn.ensures
        )
        if trivial and not instantiated and not loop_lets and fn.tactics is None:
            # goal is `Unit` / `Unit {0}` — `tt` proves it
            return f"?{spec_name}" if self.ctx.holes else "tt"  # type: ignore[union-attr]
        trees = list(fn.ensures) + [fn.body] + list(fn.requires) + loop_goal_exprs
        for _, _, _, reqs, ens in instantiated:
            trees += reqs + ens
        trees += self._spec_bodies(trees)
        if self.ctx.holes:  # type: ignore[union-attr]
            if any(self._uses_divmod(t) for t in trees):
                self.ctx.use("division")  # type: ignore[union-attr]
            self.ctx.use("linear")  # type: ignore[union-attr]
            return f"?{spec_name}"
        req_pool = list(zip(req_binders, fn.requires))
        lets: list[str] = []
        rat_pool = [*req_pool, *loop_facts]
        if instantiated:
            # `en`/`rq` lets are ▸-fed into the ℚ channel: the callee's
            # instantiated `ensures` is a fact `reify` reads, unlike the
            # ℤ channel where they stay opaque.
            lets, rat_pool = self._callee_lets(
                instantiated, taken, rat_pool, fn.body
            )
        if trivial:
            # `tt` proves a Unit goal — the en-lets still carry facts but
            # no tactic list is emitted, so no imports are recorded.
            final = "tt"
        elif fn.tactics is not None:
            # `tactics=` on @pa.contract: the verbatim `first_of` argument
            # list replaces the default cascade — or, with `term=`, the
            # whole verbatim proof term (`first_of` holds no raw terms).
            self._register_tactic_imports(fn.tactics)
            final = (
                fn.tactics
                if fn.tactics_term
                else f"first_of ({fn.tactics})"
            )
        else:
            def _cascade() -> str:
                sets = ["linear"]
                sets += self._lemma_entries()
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
                # `up`-wrapped fuel sources need `one_part` (the ℤ→ℕ
                # parts lemma) in the tactic list for omega/grind to
                # case-split.
                one_parts: list[Expr] = []
                for t in trees:
                    _tonat_sources(t, one_parts)
                for q in dict.fromkeys(one_parts):
                    self.ctx.use("one_part")  # type: ignore[union-attr]
                    sets.append(f"one_part ({self.render(q)})")
                lst = f"({', '.join(sets)})"
                return (
                    f"first_of (omega {lst}, "
                    f"grind {lst}{_grind_budget(trees)})"
                )

            if instantiated or loop_lets:
                final = self._solver_spec_proof(
                    list(fn.ensures),
                    self._solver_facts(list(fn.requires), req_binders),
                    _cascade,
                    body=fn.body,
                    rfacts=rat_pool,
                    taken=taken,
                    rat_ok=True,
                    z_ok=False,
                )
            else:
                final = self._solver_spec_proof(
                    list(fn.ensures),
                    self._solver_facts(list(fn.requires), req_binders),
                    _cascade,
                    body=fn.body,
                    rfacts=req_pool,
                    taken=taken,
                    rat_ok=True,
                )
        if not instantiated and not loop_lets:
            return final
        return " ".join([*lets, *loop_lets, final])

    def _collect_sites(
        self,
        body: Expr,
        skip: "frozenset[CalleeRef] | None",
        taken: set[str],
        sum_lets: bool = False,
    ) -> tuple[
        list[
            tuple[
                Function,
                Expr,
                tuple[tuple[Expr, bool], ...],
                list[Expr],
                list[Expr],
            ]
        ],
        list[str],
        list[Expr],
        list[tuple[str, Expr]],
    ]:
        """Instantiate callee contracts at `call` sites (post-order) and
        build `en` lets for `loopcall` sites. Each site carries its `ite`
        path (`(cond, polarity)` pairs) so `_callee_lets` can give the
        `rq`/`en` facts the implication shape `P → …` that `while` sites
        already get — a call inside a branch only ran under that
        polarity. A site whose `value` is in `skip` — the recursion
        group's calls, re-encoded as IH entries by the fuel workers — is
        excluded. `sum_lets` (a contract mentions `pa.sum`, an `lfold`
        node) additionally feeds each list helper's fold
        characterizations: `E_j src c… ≡ foldr (λ x a. d + a) 𝟘 src`
        per shadow acc, `F_j src c… a ≡ foldl (λ a x. σ) a src` per
        `"fold"` acc — generated decl names auto-appended as facts,
        never a name the user must know. Returns (instantiated sites,
        loop en-let lines, loop goal exprs for the ruleset scan,
        let-bound `(name, prop)` facts the ℚ channel can ▸-feed)."""
        skip = skip or frozenset()
        instantiated: list[
            tuple[
                Function,
                Expr,
                tuple[tuple[Expr, bool], ...],
                list[Expr],
                list[Expr],
            ]
        ] = []
        for site, site_path in _call_sites_with_paths(body):
            if site.value in skip:
                continue
            callee = self.ctx.module_fns[site.value]  # type: ignore[union-attr]
            pmap = {p.name: a for p, a in zip(callee.params, site.children)}
            instantiated.append(
                (
                    callee,
                    site,
                    site_path,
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
        # Callees inside instantiated Ψs get their own rq/en lets too —
        # under the loop site's `ite` path (`base`), the same polarity the
        # loop itself ran under.
        def instantiate_calls_in(
            psi: Expr, base: tuple[tuple[Expr, bool], ...]
        ) -> None:
            for cs, cs_path in _call_sites_with_paths(psi, base):
                if cs.value in skip:
                    continue
                callee = self.ctx.module_fns[cs.value]  # type: ignore[union-attr]
                cpmap = {p.name: a for p, a in zip(callee.params, cs.children)}
                instantiated.append(
                    (
                        callee,
                        cs,
                        cs_path,
                        [_subst_contract(r, cpmap, cs) for r in callee.requires],
                        [_subst_contract(e, cpmap, cs) for e in callee.ensures],
                    )
                )

        loop_lets: list[str] = []
        loop_goal_exprs: list[Expr] = []
        let_facts: list[tuple[str, Expr]] = []
        seen_lensum: set[str] = set()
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
                    instantiate_calls_in(t, site_path)
                path_props = [_bool_prop(c, pol) for c, pol in site_path]
                self.ctx.use("up")  # type: ignore[union-attr]
                self.ctx.use("◌≤ₙ◌")  # type: ignore[union-attr]
                site_trees = [i0, m0, post, *path_props]
                sets = self._arith_args(site_trees, [m0])
                rlst = f"({', '.join(sets)})"
                budget = _grind_budget(site_trees)
                rq = _fresh("rq", taken)
                rq_ty = " → ".join(
                    [*(f"({self.render(p)})" for p in path_props),
                     f"({self.render(i0)})"]
                )
                loop_lets.append(
                    f"let {rq} : {rq_ty} = "
                    f"first_of (omega {rlst}, grind {rlst}{budget}) in"
                )
                rqm = _fresh("rq", taken)
                m0s = self.render(m0)
                loop_lets.append(
                    f"let {rqm} : (up ({m0s}) ≤ₙ up ({m0s})) = "
                    f"first_of (omega {rlst}, grind {rlst}{budget}) in"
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
                    let_facts.append((en, post))
                else:
                    en_ty = " → ".join(
                        [*(f"({self.render(p)})" for p in path_props),
                         f"({post_s})"]
                    )
                    elst = f"({', '.join([*sets, app, rqm, rq])})"
                    loop_lets.append(
                        f"let {en} : {en_ty} = "
                        f"first_of (omega {elst}, grind {elst}{budget}) in"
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
                instantiate_calls_in(psi, site_path)
            loop_goal_exprs.extend(en_exprs)
            en_type = (
                en_exprs[0]
                if len(en_exprs) == 1
                else Expr("all", Sort.PROP, children=tuple(en_exprs))
            )
            en = _fresh("en", taken)
            app = f"{self.ctx.loop_spec_names[h.id]} {self._app_args(site.children)}"  # type: ignore[union-attr]
            loop_lets.append(f"let {en} : ({self.render(en_type)}) = {app} in")
            let_facts.append((en, en_type))
            if not isinstance(h, ListLoopHelper):
                continue
            # scaffolding facts, let-bound so the final cascade reads
            # them: `len (E src c…)` relations per list shadow — the
            # exact `≡ len src` for ≡1-element deltas (via `E_length`,
            # premise `(λ _a. grind (lengths))`), the `≤ len src` bound
            # for other ≤1-element deltas (via `E_lenle`) — and the
            # family's `Σ len E_j ≡ len src` complementarity sum.
            src_arg, cap_args = site.children[0], site.children[1 : 1 + ncap]
            if sum_lets:
                # `pa.sum` appears in the contract — feed the cascade
                # the `≡ foldr`/`≡ foldl` characterization of every acc
                # that has one (the `x`-element/`a`-accumulator binder
                # keys of the `lfold` node are renamed onto the LFOLD
                # sentinels so each renders as the decl's own step).
                for j in range(len(h.accs)):
                    ty = h.acc_tys[j]
                    ev = Expr(
                        "var", h.elem_ty.sort, value=LFOLD_ELEM, ty=h.elem_ty
                    )
                    av = Expr("var", ty.sort, value=LFOLD_ACC, ty=ty)
                    if h.shadows[j] is not None:
                        d = _subst_var(h.shadows[j], LOOP_ELEM, ev)
                        for (c, _), arg in zip(h.caps, cap_args):
                            d = _subst_var(d, LOOP_CAP + c, arg)
                        step = (
                            Expr("append", ty.sort, children=(d, av), ty=ty)
                            if ty.listish
                            else Expr(
                                "binop", ty.sort, value="+",
                                children=(d, av), ty=ty,
                            )
                        )
                        zero = (
                            Expr.list((), ty=ty)
                            if ty.listish
                            else Expr.const(0)
                        )
                        rhs = Expr(
                            "lfold", ty.sort, value="r",
                            children=(src_arg, zero, step), ty=ty,
                        )
                        lhs = Expr(
                            "shadowcall", ty.sort, value=(h.id, j),
                            children=(src_arg, *cap_args), ty=ty,
                        )
                        char = self.ctx.shadow_aux_names[(h.id, j)][0]  # type: ignore[union-attr]
                        app_args = (src_arg, *cap_args)
                    elif h.acc_ops[j] == "fold":
                        acc_arg = site.children[1 + ncap + j]
                        sigma = _subst_var(
                            h.deltas[j], LOOP_ACC + h.accs[j], av
                        )
                        sigma = _subst_var(sigma, LOOP_ELEM, ev)
                        for (c, _), arg in zip(h.caps, cap_args):
                            sigma = _subst_var(sigma, LOOP_CAP + c, arg)
                        rhs = Expr(
                            "lfold", ty.sort, value="l",
                            children=(src_arg, acc_arg, sigma), ty=ty,
                        )
                        lhs = Expr(
                            "foldcall", ty.sort, value=(h.id, j),
                            children=(src_arg, *cap_args, acc_arg), ty=ty,
                        )
                        char = self.ctx.fold_char_names[(h.id, j)]  # type: ignore[union-attr]
                        app_args = (src_arg, *cap_args, acc_arg)
                    else:
                        continue
                    goal = Expr(
                        "cmp", Sort.PROP, value="==", children=(lhs, rhs)
                    )
                    en = _fresh("en", taken)
                    app = f"{char} {self._app_args(app_args)}"
                    loop_lets.append(
                        f"let {en} : ({self.render(goal)}) = {app} in"
                    )
                    let_facts.append((en, goal))
            for j, sh in enumerate(h.shadows):
                if sh is None or not h.acc_tys[j].listish:
                    continue
                aux = self.ctx.shadow_aux_names[(h.id, j)]  # type: ignore[union-attr]
                e_app = Expr(
                    "shadowcall", h.acc_tys[j].sort, value=(h.id, j),
                    children=(src_arg, *cap_args), ty=h.acc_tys[j],
                )
                e_len = Expr("len", Sort.INT, children=(e_app,), ty=Ty.INT)
                src_len = Expr("len", Sort.INT, children=(src_arg,), ty=Ty.INT)
                if _len_eq1(sh):
                    goal = Expr(
                        "cmp", Sort.PROP, value="==", children=(e_len, src_len)
                    )
                    en = _fresh("en", taken)
                    app = (
                        f"{aux[1]} {self._app_args((src_arg, *cap_args))} "
                        f"(λ _a. grind (linear, lengths){_grind_budget([sh])})"
                    )
                elif aux[2]:
                    goal = Expr(
                        "cmp", Sort.PROP, value="<=", children=(e_len, src_len)
                    )
                    en = _fresh("en", taken)
                    app = f"{aux[2]} {self._app_args((src_arg, *cap_args))}"
                else:
                    continue
                self.ctx.use("linear")  # type: ignore[union-attr]
                self.ctx.use("lengths")  # type: ignore[union-attr]
                loop_goal_exprs.append(goal)
                loop_lets.append(
                    f"let {en} : ({self.render(goal)}) = {app} in"
                )
                let_facts.append((en, goal))
            fam = self.ctx.lensum_members.get(h.id)  # type: ignore[union-attr]
            if fam is not None and fam.name not in seen_lensum:
                seen_lensum.add(fam.name)
                terms = [
                    Expr(
                        "len", Sort.INT,
                        children=(
                            Expr(
                                "shadowcall", Sort.LIST, value=(hid, j),
                                children=(src_arg, *cap_args),
                                ty=self.ctx.loop_helpers[hid].acc_tys[j],  # type: ignore[union-attr]
                            ),
                        ),
                        ty=Ty.INT,
                    )
                    for hid, j in fam.members
                ]
                total = terms[0]
                for t in terms[1:]:
                    total = Expr(
                        "binop", Sort.INT, value="+", children=(total, t)
                    )
                goal = Expr(
                    "cmp", Sort.PROP, value="==",
                    children=(total, Expr("len", Sort.INT, children=(src_arg,), ty=Ty.INT)),
                )
                en = _fresh("en", taken)
                app = f"{fam.name} {self._app_args((src_arg, *cap_args))}"
                loop_goal_exprs.append(goal)
                loop_lets.append(
                    f"let {en} : ({self.render(goal)}) = {app} in"
                )
                let_facts.append((en, goal))
        return instantiated, loop_lets, loop_goal_exprs, let_facts

    def _callee_lets(
        self,
        instantiated: list[
            tuple[
                Function,
                Expr,
                tuple[tuple[Expr, bool], ...],
                list[Expr],
                list[Expr],
            ]
        ],
        taken: set[str],
        pool: "list[tuple[str, Expr]]",
        body: Expr | None,
    ) -> "tuple[list[str], list[tuple[str, Expr]]]":
        """`let rq/en` lines for instantiated callee contracts; also the
        `(name, prop)` feed pool for the ℚ channel, grown by each let —
        a `rq` proven by `with`/`lin` keeps the cascade as fallback.

        Under an `ite` path the facts take the implication shape `P → …`
        that `while` sites already get: the call only ran under that
        polarity, so the `rq` subgoal proves `P → requires` (the path
        conditions are premises the cascade can spend) and the `en` fact
        is `P → ensures` — unconditional lets either way (an implication
        needn't hold to be let). Implication-shaped lets aren't ▸-fed to
        the ℚ channel — like `while` `en`s, they stay cascade-visible."""
        lets: list[str] = []
        for callee, site, site_path, reqs, ens in instantiated:
            path_props = [_bool_prop(c, pol) for c, pol in site_path]
            prefix = [f"({self.render(p)})" for p in path_props]
            rq_names: list[str] = []
            for r in reqs:
                rq = _fresh("rq", taken)
                proof = (
                    self._rat_prop_proof(r, pool, body, taken)
                    if not path_props
                    else None
                )
                if proof is None:
                    trees = [r, *path_props]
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
                    proof = (
                        f"first_of (omega {rlst}, "
                        f"grind {rlst}{_grind_budget(trees)})"
                    )
                rq_ty = " → ".join([*prefix, f"({self.render(r)})"])
                lets.append(f"let {rq} : {rq_ty} = {proof} in")
                rq_names.append(rq)
                if not path_props:
                    pool.append((rq, r))
            if ens:
                en = _fresh("en", taken)
                goal = " × ".join(f"({self.render(e)})" for e in ens)
                app = self.ctx.qual(  # type: ignore[union-attr]
                    callee.module, self.ctx.spec_names[callee.ref]
                )
                if site.children:
                    app += f" {self._app_args(site.children)}"
                if not path_props:
                    if rq_names:
                        app += " " + " ".join(rq_names)
                    lets.append(f"let {en} : ({goal}) = {app} in")
                    pool.append(
                        (
                            en,
                            ens[0]
                            if len(ens) == 1
                            else Expr("all", Sort.PROP, children=tuple(ens)),
                        )
                    )
                else:
                    en_ty = " → ".join([*prefix, f"({goal})"])
                    site_trees = [*reqs, *ens, *path_props]
                    sets = self._arith_args(site_trees, [], site_trees)
                    elst = f"({', '.join([*sets, app, *rq_names])})"
                    lets.append(
                        f"let {en} : {en_ty} = "
                        f"first_of (omega {elst}, "
                        f"grind {elst}{_grind_budget(site_trees)}) in"
                    )
        return lets, pool

    @staticmethod
    def _uses_divmod(e: Expr) -> bool:
        if e.kind == "binop" and e.value in ("//", "%"):
            return True
        return any(_Renderer._uses_divmod(c) for c in e.children)


def _call_sites_with_paths(
    body: Expr, base: tuple[tuple[Expr, bool], ...] = ()
) -> list[tuple[Expr, tuple[tuple[Expr, bool], ...]]]:
    """`call` nodes in post-order — a call's argument calls come first, so
    their facts are let-bound before the outer site needs them — each with
    the `ite` path conditions enclosing it (`(cond, polarity)` pairs like
    `_group_call_paths`; a call inside a test sits at the enclosing path
    level). `base` seeds the walk — the enclosing loop site's path for
    calls inside helper Ψ/invariant terms."""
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
        if e.kind == "call" and e not in seen:
            seen.add(e)
            out.append((e, path))

    walk(body, base)
    return out


def _scalar_ty(sort: Sort) -> Ty:
    ty = ty_of_sort(sort)
    assert ty is not None, f"non-scalar sort {sort}"
    return ty


def _deadify(e: Expr, refs: dict[CalleeRef, Ty]) -> Expr:
    """Replace `call` nodes into the recursion group with dead constants
    — the body of an `f_rec zero` clause, where no fuel remains for a
    nested call. `refs` maps the call refs to deadify (the self-ref of a
    single recursive fn, or every member of a mutual group) to their
    return types."""
    if e.kind == "call" and e.value in refs:
        return dead_expr(refs[e.value])
    if e.children:
        children = tuple(_deadify(c, refs) for c in e.children)
        if e.kind == "proj" and children[0].kind == "tuple":
            # proj on the fresh dead literal — collapse like the frontend does
            return children[0].children[int(e.value)]
        return dataclasses.replace(e, children=children)
    return e


def _group_call_paths(
    body: Expr, refs: frozenset[CalleeRef]
) -> list[tuple[Expr, tuple[tuple[Expr, bool], ...]]]:
    """`call` nodes into `refs` — the recursion group's call sites:
    self-calls of one `decreases` fn, or all member calls of a mutual
    group — in post-order, each with the `ite` path conditions enclosing
    it (`(Bool test, taken polarity)` pairs). A call inside a test sits
    at the enclosing path level."""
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
        if e.kind == "call" and e.value in refs:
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


def _ite_count(e: Expr) -> int:
    """`ite`/`cond` nodes in a tree — the driver of `grind`'s
    case-splitting cost."""
    return (1 if e.kind == "ite" else 0) + sum(
        _ite_count(c) for c in e.children
    )


# `grind (…) steps n` — a call-arg after the ruleset list, which antt
# caps at 12.8M. The 4M default suffices until the goal carries several
# nested `cond`s (each split multiplies the remaining work — a two-list
# `match` nest overflows it), so the budget scales with the goal trees'
# `ite` count.
_GRIND_STEPS_PER_ITE = 3_000_000
_GRIND_STEPS_CAP = 12_800_000


def _grind_budget(trees: list[Expr]) -> str:
    """` steps N` suffix for a `grind (…)` call, or "" when the `ite`
    count stays inside grind's 4M default."""
    steps = sum(_ite_count(t) for t in trees) * _GRIND_STEPS_PER_ITE
    if steps <= 4_000_000:
        return ""
    return f" steps {min(steps, _GRIND_STEPS_CAP)}"


def _const_int_term(e: Expr) -> bool:
    """A numeral-shaped int term: a literal, possibly negated."""
    if e.kind == "const" and e.sort is Sort.INT:
        return True
    inner = e.children[0] if e.children else None
    return (
        e.kind == "neg"
        and inner is not None
        and inner.kind == "const"
        and inner.sort is Sort.INT
    )


def _has_nonlinear_int(e: Expr) -> bool:
    """An int `*` between two non-numeral subterms or a `**` power —
    the solver-channel trigger. `x * 2`/`2 * x` stay linear (omega's
    numeral scaling already covers them). Descent stops at anything
    `reify` reads as an opaque atom (`cond`/`ite`, calls, collection
    reads, `isnone`…): a `*` buried inside one is invisible to the
    solvers but visible to `grind`'s case splits, so it must not
    trigger. `binop`/`neg` are the term algebra; `old`/`result`/
    `up`/`of_nat` are the transparent wrappers the solver instances
    read through."""
    if e.sort is Sort.PROP:
        # the comparison wrapper itself — scan its term operands
        return any(_has_nonlinear_int(c) for c in e.children)
    if e.sort is not Sort.INT:
        return False
    if e.kind == "binop":
        if e.value == "**":
            return not _const_int_term(e.children[0])
        if e.value == "*" and not (
            _const_int_term(e.children[0]) or _const_int_term(e.children[1])
        ):
            return True
        return any(_has_nonlinear_int(c) for c in e.children)
    if e.kind in ("neg", "old", "result", "up", "ofnat", "tonat"):
        return any(_has_nonlinear_int(c) for c in e.children)
    return False


def _int_cmp(e: Expr) -> bool:
    """An int comparison proposition — the shape `reify` reads."""
    return (
        e.kind == "cmp"
        and bool(e.children)
        and e.children[0].sort is Sort.INT
    )


def _expr_eq(a: Expr, b: Expr) -> bool:
    """Structural equality ignoring `loc`/`ty` — two atoms written the
    same are the same rewrite target even when they sit at different
    source positions (`Expr.__eq__` would keep them distinct)."""
    return (
        a.kind == b.kind
        and a.sort == b.sort
        and a.value == b.value
        and len(a.children) == len(b.children)
        and all(_expr_eq(x, y) for x, y in zip(a.children, b.children))
    )


def _expr_contains(e: Expr, sub: Expr) -> bool:
    """Structural subterm check (loc-insensitive)."""
    return _expr_eq(e, sub) or any(_expr_contains(c, sub) for c in e.children)


def _expr_uniq(exprs: list[Expr]) -> list[Expr]:
    out: list[Expr] = []
    for e in exprs:
        if not any(_expr_eq(e, u) for u in out):
            out.append(e)
    return out


# Kinds whose rendered heads never occur in a type's computed form:
# clause-compiled definitions elaborate to recursor applications
# (`foldl`/`foldr`, `length`, `get_or`/`lget_or`, `get_elem?`, `take`,
# `drop`, `◌++◌`, `cond`, `Option-elim`, `fraction`), and the generated
# `L`/`E`/`F` loop decls are erased by the spec's `unfolding` line. A
# `with` atom containing one is a pattern `rw` can't find.
_RAT_UNSTABLE_KINDS = frozenset(
    {
        "loopcall",
        "shadowcall",
        "foldcall",
        "lfold",
        "oget",
        "getor",
        "getelem",
        "len",
        "take",
        "drop",
        "append",
        "ite",
        "isnone",
        "frac",
    }
)

# Clause-compiled operator heads — `◌^◌` (recursion on the exponent),
# `◌//◌`/`◌%◌` (Euclidean recursion) — vs `+`/`-`/`*`/`/` on ℚ, which
# are single-rhs abbreviations and stay findable.
_RAT_UNSTABLE_BINOPS = frozenset({"**", "//", "%"})


def _rat_stable(e: Expr) -> bool:
    """Does `e`'s rendered form survive the ▸-applied type's
    computation? `rw` matches a `with` atom's surface form, so the atom
    must reach the computed type unchanged — a var, a `.f`/`.j`
    projection, a contract `call` (`pub` defs unfold only where named),
    or a single-rhs head like `rdiv`/`of_int`/`up` all survive."""
    if e.kind in _RAT_UNSTABLE_KINDS:
        return False
    if e.kind == "binop" and e.value in _RAT_UNSTABLE_BINOPS:
        return False
    return all(_rat_stable(c) for c in e.children)


def _rat_lit(e: Expr) -> bool:
    """A ℚ literal the bridge lemmas turn into a `lit` atom — `of_int`
    of an int literal or `of_nat`-form, `fraction` of a nonnegative int
    literal (`neg_of_nat` numerators have no bridge — they stay atoms)."""
    if e.kind == "ofint":
        return e.children[0].kind in ("const", "ofnat")
    if e.kind == "frac":
        return e.children[0].kind == "const" and int(e.children[0].value) >= 0
    return False


def _prop_leaf(e: Expr, spec_bodies: "dict[CalleeRef, SpecDecl]") -> Expr:
    """Chase a `specref` leaf to its abbrev body — an `abbrev pub` is
    transparent, so `reify` sees the spec's statement, not its name."""
    seen: set[CalleeRef] = set()
    while e.kind == "specref":
        ref = e.value
        assert isinstance(ref, CalleeRef)
        if ref in seen:
            return e
        seen.add(ref)
        decl = spec_bodies.get(ref)
        if decl is None:
            return e
        e = decl.body
    return e


def _prop_conjuncts(e: Expr) -> list[tuple[Expr, str]]:
    """(leaf prop, projection suffix) pairs of an `all`/`pand`
    conjunction — mirroring the right-nested `×` (`infixr 2`) a binder
    `h : A × B × C` projects as `h.0`, `h.1.0`, `h.1.1`."""
    if e.kind == "pand" and len(e.children) == 2:
        return [
            *[(l, ".0" + s) for l, s in _prop_conjuncts(e.children[0])],
            *[(l, ".1" + s) for l, s in _prop_conjuncts(e.children[1])],
        ]
    if e.kind == "all" and len(e.children) > 1:
        # `all` renders `A × B × C` — a FLAT n-tuple (`×` flattens an
        # unparenthesized chain), so child i projects as `h.i`.
        out: list[tuple[Expr, str]] = []
        for i, c in enumerate(e.children):
            out.extend((l, f".{i}" + s) for l, s in _prop_conjuncts(c))
        return out
    return [(e, "")]


def _right_tuple(terms: list[str]) -> str:
    """A flat tuple literal — the proof-term shape of `×` goals
    (`×` is flat: `(a, b, c)` is one triple): `[t]` -> `t`,
    `[a, b, c]` -> `(a, b, c)`."""
    if len(terms) == 1:
        return terms[0]
    return "(" + ", ".join(terms) + ")"


def _loop_sites_with_paths(body: Expr) -> list[tuple[Expr, tuple[tuple[Expr, bool], ...]]]:
    """`loopcall` nodes in post-order, each with its `ite` path —
    `(cond, polarity)` pairs like `_group_call_paths`. A `while` site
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
    `get_or`/`get_elem?` indexing facts; `of_nat-add` pushes `of_nat`
    through the `+`s between `length`s (the `lensum`/`E_length` let
    goals)."""
    if e.kind in ("append", "len", "take"):
        out.add("lengths")
    if e.kind in ("getelem", "getor", "shadowcall", "drop", "foldcall"):
        out.add("elements")
        out.add("lengths")
    if (
        e.kind == "binop"
        and e.value in ("+", "-")
        and _expr_has_kind(e, "len")
    ):
        out.add("of_nat-add")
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
    if op == "fold":
        # `F_j src c… a` — the named fold is the invariant RHS itself.
        return Expr(
            "foldcall", ty.sort, value=(h.id, j),
            children=(
                src,
                *(Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps),
                acc,
            ),
            ty=ty,
        )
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


def _expr_key(e: Expr) -> tuple:
    """A structural, position- and type-insensitive key for `Expr`s —
    for comparing iterated sources, guards and captures across helpers
    (different `loc`s of the same variable still compare equal)."""
    return (
        e.kind,
        e.sort,
        e.value,
        tuple(_expr_key(c) for c in e.children),
    )


def _lit_len(e: Expr) -> int | None:
    """Static length of a list literal — `None` for anything else."""
    if e.kind == "list":
        return len(e.children)
    return None


def _len_le1(e: Expr) -> bool:
    """`len e ≤ 1` statically: a list literal of ≤ 1 element, or an
    `ite` both of whose arms satisfy it — the shape of filtered and
    singleton appends."""
    if e.kind == "ite" and len(e.children) == 3:
        return _len_le1(e.children[1]) and _len_le1(e.children[2])
    l = _lit_len(e)
    return l is not None and l <= 1


def _len_eq1(e: Expr) -> bool:
    """`len e ≡ 1` statically — `E`'s per-element contribution is
    provably one element (`[e]`, `ite g [a] [b]`)."""
    if e.kind == "ite" and len(e.children) == 3:
        return _len_eq1(e.children[1]) and _len_eq1(e.children[2])
    return _lit_len(e) == 1


def _filter_guard(sh: Expr) -> Expr | None:
    """The guard of a `cond`-filtered element append `ite g [x] []` —
    `None` for other delta shapes."""
    if sh.kind == "ite" and len(sh.children) == 3:
        t, el = sh.children[1], sh.children[2]
        if (
            t.kind == "list"
            and len(t.children) == 1
            and t.children[0].kind == "var"
            and t.children[0].value == LOOP_ELEM
            and el.kind == "list"
            and not el.children
        ):
            return sh.children[0]
    return None


def _atom_vec(
    l: Expr, r: Expr, op: str, pair: tuple[tuple, tuple] | None
) -> "tuple[tuple[bool, bool, bool] | None, tuple[tuple, tuple]]":
    """A `cmp` atom as a truth vector over the three order states
    `(a < b, a ≡ b, b < a)` of the family's canonical pair (`pair` as
    `_expr_key`s — the first atom seen fixes it)."""
    kl, kr = _expr_key(l), _expr_key(r)
    if pair is None:
        pair = (kl, kr)
        flipped = False
    elif (kl, kr) == pair:
        flipped = False
    elif (kr, kl) == pair:
        flipped = True
    else:
        return None, pair
    vec = {
        "<": (True, False, False),
        "<=": (True, True, False),
        ">": (False, False, True),
        ">=": (False, True, True),
        "==": (False, True, False),
        "!=": (True, False, True),
    }[op]
    if flipped:
        vec = (vec[2], vec[1], vec[0])
    return vec, pair


def _guard_vec(
    e: Expr, pair: tuple[tuple, tuple] | None
) -> "tuple[tuple[bool, bool, bool] | None, tuple[tuple, tuple] | None]":
    """A `cond` guard's truth vector over the pair's three order states —
    `None` when the guard is not a Boolean combination of integer
    comparisons over the family's single pair."""
    if e.kind == "not":
        v, pair = _guard_vec(e.children[0], pair)
        return (None if v is None else tuple(not x for x in v)), pair
    if e.kind == "binop" and e.value in ("&&", "||"):
        lv, pair = _guard_vec(e.children[0], pair)
        rv, pair = _guard_vec(e.children[1], pair)
        if lv is None or rv is None:
            return None, pair
        op = all if e.value == "&&" else any
        return tuple(op(x) for x in zip(lv, rv)), pair
    if (
        e.kind == "cmp"
        and e.sort is Sort.BOOL
        and e.value in ("<", "<=", ">", ">=", "==", "!=")
        and e.children[0].sort is Sort.INT
        and e.children[1].sort is Sort.INT
    ):
        return _atom_vec(e.children[0], e.children[1], str(e.value), pair)
    if e.kind == "const" and e.sort is Sort.BOOL:
        return (bool(e.value),) * 3, pair
    return None, pair


def _shadow_contrib(
    sh: Expr, pair: tuple[tuple, tuple] | None
) -> "tuple[tuple[bool, bool, bool] | None, int, int] | None":
    """A shadow delta's per-element length contribution —
    `(guard-vector | None for unconditional, len when guard, len when
    ¬guard)` — or `None` when the delta's length isn't statically ≤ 1
    or its guard isn't over the family's order pair."""
    if sh.kind == "ite" and len(sh.children) == 3:
        lt, le = _lit_len(sh.children[1]), _lit_len(sh.children[2])
        if lt is None or le is None or lt > 1 or le > 1:
            return None
        v, _ = _guard_vec(sh.children[0], pair)
        if v is None:
            return None
        return (v, lt, le)
    l = _lit_len(sh)
    if l is None or l > 1:
        return None
    return (None, l, l)


@dataclasses.dataclass(frozen=True)
class _LensumFamily:
    """A complementary set of list-shadow accs whose guards are jointly
    exhaustive and exclusive — `Σ_j len (E_j xs c…) ≡ len xs`. Members
    are `(helper id, acc index)` pairs, ordered by emission."""

    name: str
    members: tuple[tuple[str, int], ...]
    helper: "ListLoopHelper"  # the first member's helper — sig source


def _lensum_family(
    members: list[tuple["ListLoopHelper", int]],
) -> tuple[tuple[str, int], ...] | None:
    """The complementary family these shadows form — `(helper id, j)`
    members — or `None` when their deltas' guards don't cover the three
    order states of one comparison pair exactly once each."""
    if len(members) < 2:
        return None
    pair: tuple[tuple, tuple] | None = None
    terms = []
    for h, j in members:
        sh = h.shadows[j]
        assert sh is not None
        # find the family's pair from the first ite-guarded delta
        if pair is None and sh.kind == "ite" and len(sh.children) == 3:
            c = sh.children[0]
            for atom in _cmp_atoms(c):
                pair = (_expr_key(atom[0]), _expr_key(atom[1]))
                break
        terms.append((h, j, sh))
    out = []
    for h, j, sh in terms:
        c = _shadow_contrib(sh, pair)
        if c is None:
            return None
        out.append((h, j, c))
    for s in range(3):
        total = 0
        for _, _, (vec, lt, le) in out:
            total += lt if vec is None or vec[s] else le
        if total != 1:
            return None
    return tuple((h.id, j) for h, j, _ in out)


def _cmp_atoms(e: Expr, out: list[tuple[Expr, Expr]] | None = None) -> list[tuple[Expr, Expr]]:
    """`cmp` atoms of a Bool expression, in order."""
    if out is None:
        out = []
    if e.kind == "cmp":
        out.append((e.children[0], e.children[1]))
    for c in e.children:
        _cmp_atoms(c, out)
    return out


def _subst_var(e: Expr, key: str, repl: Expr) -> Expr:
    """Replace `var` nodes keyed `key` (`elem`/`cap:*`) by `repl`."""
    if e.kind == "var" and e.value == key:
        return repl
    if not e.children:
        return e
    return dataclasses.replace(
        e, children=tuple(_subst_var(c, key, repl) for c in e.children)
    )


def _decl_frag(name: str) -> str:
    """A decl-name fragment from a loop-variable label — `", ".join`
    tuple targets become `a_b`; empty -> `x`."""
    frag = re.sub(r"[^0-9A-Za-z]+", "_", name).strip("_")
    return frag or "x"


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
        children = tuple(
            _subst_contract(c, param_map, call_node) for c in e.children
        )
        if e.kind == "proj":
            # `.j` / `.f` of a fresh literal collapses (AnTT can't type a
            # bare `record {…}.f` either — keep the IR-level reduction)
            return Expr.proj(children[0], int(e.value), loc=e.loc)
        if e.kind == "attr":
            return Expr.attr(children[0], str(e.value), loc=e.loc)
        return dataclasses.replace(e, children=children)
    return e


def _fresh(base: str, taken: set[str]) -> str:
    i = 1
    while f"{base}{i}" in taken:
        i += 1
    name = f"{base}{i}"
    taken.add(name)
    return name


def _topo_units(fns: list[Function]) -> list[list[Function]]:
    """Order emission units so every callee's unit precedes its callers'
    — AnTT names see only what stands above them. A unit is one function
    or one mutual-recursion group (a call-graph SCC: its members emit
    together as `mutual` blocks, in source order). Cross-group call
    cycles can't exist — the members' callers/callees edge whole units.
    Foreign-module callees live in their own `pub mod` — not ordered
    here."""
    by_ref = {f.ref: f for f in fns}
    ref_to_unit: dict[CalleeRef, int] = {}
    units: list[list[Function]] = []
    for f in fns:
        if f.ref in ref_to_unit:
            continue
        idx = len(units)
        members = [by_ref[r] for r in f.group] if f.group else [f]
        units.append(members)
        for g in members:
            ref_to_unit[g.ref] = idx

    done: set[int] = set()
    out: list[list[Function]] = []

    def emit(u: int) -> None:
        if u in done:
            return
        done.add(u)
        for f in units[u]:
            for callee in f.calls:
                v = ref_to_unit.get(callee)
                if v is not None:
                    emit(v)
        out.append(units[u])

    for i in range(len(units)):
        emit(i)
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


def _ext_refs(*trees: Expr) -> list[AnttRef]:
    """Unique `pa.antt` refs in the trees."""
    refs: list[AnttRef] = []
    seen: set[AnttRef] = set()

    def walk(e: Expr) -> None:
        if e.kind == "anttref":
            ref = e.value
            assert isinstance(ref, AnttRef)
            if ref not in seen:
                seen.add(ref)
                refs.append(ref)
        for c in e.children:
            walk(c)

    for t in trees:
        walk(t)
    return refs


def _ext_decls(*trees: Expr) -> list[str]:
    """Sorted unique scope names the trees' `pa.antt` refs import under
    (the `as_` rename when given, else the decl name) — the `unfolding`
    entries a spec needs for tactics to see through the external
    declarations it mentions (they must be `unfoldable pub`)."""
    return sorted({(r.asname or r.decl) for r in _ext_refs(*trees)})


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


def _ensure_lib_mounts(proj: Path, antt_home: str) -> None:
    """Satisfy a `pa.antt` library's mounts against the AnTT home.

    Spec libraries typically declare `"std": "lib"` / `"native":
    "lib/native"` — the bundled lib lives under the AnTT home, not in
    the user's project, so the `lib` dir only exists if someone linked
    it by hand. For each mount whose relative path doesn't resolve under
    the project but does under `antt_home`, create a symlink there
    (absolute target — nothing user-specific enters the project tree).
    A mount that resolves nowhere raises with the convention spelled
    out, instead of failing deep inside `antt` with a mount error.
    """
    cfg_path = proj / "antt-project.json"
    try:
        cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return
    mounts = cfg.get("mounts")
    if not isinstance(mounts, dict):
        return
    # Shortest paths first: a `lib/native` mount is covered once `lib`
    # is linked.
    items = sorted(
        mounts.items(),
        key=lambda kv: len(PurePosixPath(str(kv[1])).parts),
    )
    for mname, mpath in items:
        if not isinstance(mpath, str) or Path(mpath).is_absolute():
            continue
        target = proj / mpath
        if target.exists():
            continue
        home_dir = Path(antt_home) / mpath
        if not home_dir.exists():
            raise PyanttError(
                f"`pa.antt` library {cfg_path} mounts `{mname}` at "
                f"`{mpath}`, which exists neither in the project nor "
                f"under the AnTT home ({antt_home}) — create the mount "
                "(e.g. a `lib` symlink to the AnTT home's `lib/`) or "
                "fix the library's antt-project.json"
            )
        if target.is_symlink():
            target.unlink()  # stale link from an earlier AnTT home
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(home_dir.resolve())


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
    """Order spec/lemma decls so applied abbrevs precede their users —
    foreign-module spec deps live in their own `pub mod`."""
    by_name = {CalleeRef(d.module, d.name): d for d in decls}
    done: set[CalleeRef] = set()
    out: list[SpecDecl] = []

    def emit(d: SpecDecl) -> None:
        ref = CalleeRef(d.module, d.name)
        if ref in done:
            return
        done.add(ref)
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
            _ensure_lib_mounts(Path(root), antt_home)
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
    # python module name -> flat antt module name (`sub.x` -> `sub__x`)
    mods = {m: _antt_mod_name(m) for m in by_module}
    # The generated solver-instances module takes the first free name —
    # a python module literally named `SolverZ.py` would otherwise share
    # it. `ctx.solver_mod` is its qualified name, the key `use_ext` puts
    # on solver imports so this same flag detects "solver used" below.
    solver_mod = sanitize("SolverZ", set(mods.values()))
    solver_mod_qual = f"pyantt.{solver_mod}"
    solver_used = False
    reals_used = False

    # Pass 1 — name tables. Cross-module `call`/`specref`/record
    # references resolve through the CalleeRef-keyed globals; the
    # per-module dicts kept in `tables` drive emission order.
    g_module_fns: dict[CalleeRef, Function] = {}
    g_antt_names: dict[CalleeRef, str] = {}
    g_spec_names: dict[CalleeRef, str] = {}
    g_spec_abbrev: dict[CalleeRef, str] = {}
    g_spec_bodies: dict[CalleeRef, SpecDecl] = {}
    g_record_names: dict[tuple[str, str], str] = {}
    g_record_fields: dict[tuple[str, str], dict[str, str]] = {}
    tables: dict[str, dict[str, object]] = {}
    for module, mod_decls in sorted(by_module.items()):
        antt_mod = mods[module]
        lib_mods.append(antt_mod)
        quals = frozenset(a for m, a in mods.items() if m != module)
        spec_decls = _topo_spec_decls(
            [d for d in mod_decls if isinstance(d, SpecDecl)]
        )
        units = _topo_units([d for d in mod_decls if isinstance(d, Function)])
        fns = [f for u in units for f in u]
        used_names: set[str] = set(quals)
        spec_abbrev_names = {
            d.name: sanitize(d.name, used_names) for d in spec_decls
        }
        lemma_proof_names = {
            d.name: sanitize(f"{spec_abbrev_names[d.name]}_proof", used_names)
            for d in spec_decls
            if d.kind == SpecKind.LEMMA
        }
        antt_names: dict[str, str] = {}
        for fn in fns:
            antt_names[fn.name] = sanitize(fn.name, used_names)
        spec_names = {
            fn.name: sanitize(f"{antt_names[fn.name]}_spec", used_names) for fn in fns
        }
        for fn in fns:
            g_module_fns[fn.ref] = fn
            g_antt_names[fn.ref] = antt_names[fn.name]
            g_spec_names[fn.ref] = spec_names[fn.name]
        for d in spec_decls:
            ref = CalleeRef(module, d.name)
            g_spec_abbrev[ref] = spec_abbrev_names[d.name]
            g_spec_bodies[ref] = d
        loop_helpers: dict[str, "LoopHelper | ListLoopHelper"] = {}
        loop_names: dict[str, str] = {}
        loop_spec_names: dict[str, str] = {}
        shadow_names: dict[tuple[str, int], str] = {}
        # scaffolding decls per shadow: (fold-char name, property name,
        # lenle name, elems name) — `""` slots are not emitted
        shadow_aux_names: dict[tuple[str, int], tuple[str, str, str, str]] = {}
        # general-fold accs: (helper id, acc j) -> `F_j` name and its
        # `F_j_fold` (`≡ foldl`) characterization name
        fold_names: dict[tuple[str, int], str] = {}
        fold_char_names: dict[tuple[str, int], str] = {}
        # complementary filter-shadow families — member helper id ->
        # family, emit-site helper id -> families
        lensum_members: dict[str, _LensumFamily] = {}
        lensum_emit: dict[str, list[_LensumFamily]] = {}
        # recursion encoding: worker `f_rec`, its spec, and one `f_size_i`
        # decl per group call site (self-call sites for a lone recursive
        # fn; all member calls for a mutual group)
        rec_names: dict[str, tuple[str, str, list[str]]] = {}
        for fn in fns:
            if not fn.fueled:
                continue
            worker = sanitize(f"{antt_names[fn.name]}_rec", used_names)
            worker_spec = sanitize(f"{worker}_spec", used_names)
            n_sites = len(_group_call_paths(fn.body, frozenset(fn.group or (fn.ref,))))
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
                    # `for` helpers are named for the loop variable —
                    # `<fn>_loop_<var>` (`for a, b in …` -> `_a_b`) —
                    # so a name only moves when its source names do.
                    var = h.x_name if isinstance(h, ListLoopHelper) else h.i_name
                    loop_names[h.id] = sanitize(
                        f"{antt_names[fn.name]}_loop_{_decl_frag(var)}",
                        used_names,
                    )
                loop_spec_names[h.id] = sanitize(
                    f"{loop_names[h.id]}_spec", used_names
                )
                if isinstance(h, ListLoopHelper):
                    for j in range(len(h.accs)):
                        if h.shadows[j] is not None:
                            # `E` is named for its accumulator —
                            # `<fn>_<acc>`; a generated comprehension
                            # acc (`_comp`, `__comp`, …) takes the loop
                            # variable's name instead.
                            acc = h.accs[j]
                            frag = (
                                _decl_frag(h.x_name)
                                if re.fullmatch(r"_+comp", acc)
                                else _decl_frag(acc)
                            )
                            e_name = sanitize(
                                f"{antt_names[fn.name]}_{frag}", used_names
                            )
                            shadow_names[(h.id, j)] = e_name
                            sh = h.shadows[j]
                            prop = "_length" if h.acc_tys[j].listish else "_nonneg"
                            lenle = (
                                sanitize(f"{e_name}_lenle", used_names)
                                if h.acc_tys[j].listish
                                and _len_le1(sh)
                                and not _len_eq1(sh)
                                else ""
                            )
                            elems = (
                                sanitize(f"{e_name}_elems", used_names)
                                if _filter_guard(sh) is not None
                                else ""
                            )
                            shadow_aux_names[(h.id, j)] = (
                                sanitize(f"{e_name}_fold", used_names),
                                sanitize(f"{e_name}{prop}", used_names),
                                lenle,
                                elems,
                            )
                        if h.acc_ops[j] == "fold":
                            # `F` is named for its accumulator too —
                            # `<fn>_<acc>_fold`; the `≡ foldl`
                            # characterization takes `_fold_char`.
                            f_name = sanitize(
                                f"{antt_names[fn.name]}_"
                                f"{_decl_frag(h.accs[j])}_fold",
                                used_names,
                            )
                            fold_names[(h.id, j)] = f_name
                            fold_char_names[(h.id, j)] = sanitize(
                                f"{f_name}_char", used_names
                            )
                if isinstance(h, WhileLoopHelper):
                    while_aux_names[h.id] = (
                        sanitize(f"{loop_names[h.id]}_pres", used_names),
                        sanitize(f"{loop_names[h.id]}_dec", used_names),
                    )
            # `Σ_j len (E_j xs c…) ≡ len xs` — one `<fn>_lensum` decl per
            # complementary family of `ite`-filtered shadow accs sharing
            # an iterated source and captures (e.g. `a += [x] if x<p`
            # plus `b += [x] if not x<p`, or a `<`/`==`/`>` trichotomy
            # spread over several loops). The decl renders at the last
            # member helper's block; every member's call site lets it.
            fam_groups: dict[tuple, list[tuple[ListLoopHelper, int]]] = {}
            for h in fn.loops:
                if not isinstance(h, ListLoopHelper):
                    continue
                key = (
                    _expr_key(h.source),
                    tuple((c, t) for c, t in h.caps),
                )
                for j in range(len(h.accs)):
                    if h.shadows[j] is not None and h.acc_tys[j].listish:
                        fam_groups.setdefault(key, []).append((h, j))
            for group in fam_groups.values():
                members = _lensum_family(group)
                if members is None:
                    continue
                fam = _LensumFamily(
                    sanitize(f"{antt_names[fn.name]}_lensum", used_names),
                    members,
                    group[0][0],
                )
                for hid, _ in members:
                    lensum_members[hid] = fam
                lensum_emit.setdefault(members[-1][0], []).append(fam)
        # `assert` obligations: one `f_assert_i` decl per site
        assert_names: dict[str, list[str]] = {}
        for fn in fns:
            if fn.asserts:
                assert_names[fn.name] = [
                    sanitize(f"{antt_names[fn.name]}_assert_{i + 1}", used_names)
                    for i in range(len(fn.asserts))
                ]
        # user record types — the registry is the same for every decl of
        # the module; insertion order is already declaration order, which
        # the frontend guarantees is dependency order (a record's fields
        # may only name earlier records). NamedTuples live in the same
        # registry but are plain `×`s — nothing to declare.
        mod_records: dict[str, Ty] = {}
        for d in mod_decls:
            mod_records.update(
                (n, t) for n, t in d.records.items() if t.kind == "record"
            )
        record_names = {
            n: sanitize(n, used_names) for n in mod_records
        }
        record_fields: dict[str, dict[str, str]] = {}
        for n, rty in mod_records.items():
            f_used = {record_names[n], *quals}
            record_fields[n] = {f: sanitize(f, f_used) for f in rty.fields}
        for n, rty in mod_records.items():
            g_record_names[(module, n)] = record_names[n]
            g_record_fields[(module, n)] = record_fields[n]
        tables[module] = {
            "antt_mod": antt_mod,
            "quals": quals,
            "spec_decls": spec_decls,
            "fns": fns,
            "units": units,
            "spec_abbrev_names": spec_abbrev_names,
            "lemma_proof_names": lemma_proof_names,
            "antt_names": antt_names,
            "spec_names": spec_names,
            "loop_names": loop_names,
            "loop_spec_names": loop_spec_names,
            "loop_helpers": loop_helpers,
            "shadow_names": shadow_names,
            "shadow_aux_names": shadow_aux_names,
            "fold_names": fold_names,
            "fold_char_names": fold_char_names,
            "lensum_members": lensum_members,
            "lensum_emit": lensum_emit,
            "while_aux_names": while_aux_names,
            "rec_names": rec_names,
            "assert_names": assert_names,
            "record_names": record_names,
            "record_fields": record_fields,
            "mod_records": mod_records,
        }

    # Pass 2 — one `src/<mod>.antt` per python module.
    for module, mod_decls in sorted(by_module.items()):
        t = tables[module]
        antt_mod = t["antt_mod"]  # type: ignore[assignment]
        quals = t["quals"]  # type: ignore[assignment]
        spec_decls = t["spec_decls"]  # type: ignore[assignment]
        fns = t["fns"]  # type: ignore[assignment]
        units = t["units"]  # type: ignore[assignment]
        spec_abbrev_names = t["spec_abbrev_names"]  # type: ignore[assignment]
        lemma_proof_names = t["lemma_proof_names"]  # type: ignore[assignment]
        antt_names = t["antt_names"]  # type: ignore[assignment]
        spec_names = t["spec_names"]  # type: ignore[assignment]
        loop_names = t["loop_names"]  # type: ignore[assignment]
        loop_spec_names = t["loop_spec_names"]  # type: ignore[assignment]
        loop_helpers = t["loop_helpers"]  # type: ignore[assignment]
        shadow_names = t["shadow_names"]  # type: ignore[assignment]
        shadow_aux_names = t["shadow_aux_names"]  # type: ignore[assignment]
        fold_names = t["fold_names"]  # type: ignore[assignment]
        fold_char_names = t["fold_char_names"]  # type: ignore[assignment]
        lensum_members = t["lensum_members"]  # type: ignore[assignment]
        lensum_emit = t["lensum_emit"]  # type: ignore[assignment]
        while_aux_names = t["while_aux_names"]  # type: ignore[assignment]
        rec_names = t["rec_names"]  # type: ignore[assignment]
        assert_names = t["assert_names"]  # type: ignore[assignment]
        record_names = t["record_names"]  # type: ignore[assignment]
        record_fields = t["record_fields"]  # type: ignore[assignment]
        mod_records = t["mod_records"]  # type: ignore[assignment]
        renderer = _Renderer()
        renderer.ctx = _RenderCtx(
            fn_name="",
            param_names={},
            holes=holes,
            module=module,
            mods=mods,
            quals=quals,
            module_fns=g_module_fns,
            antt_names=g_antt_names,
            spec_names=g_spec_names,
            loop_helpers=loop_helpers,
            loop_names=loop_names,
            loop_spec_names=loop_spec_names,
            shadow_names=shadow_names,
            shadow_aux_names=shadow_aux_names,
            fold_names=fold_names,
            fold_char_names=fold_char_names,
            lensum_members=lensum_members,
            lensum_emit=lensum_emit,
            while_aux_names=while_aux_names,
            antt_ref_mods=ref_mods,
            record_names=g_record_names,
            record_fields=g_record_fields,
            spec_abbrev_names=g_spec_abbrev,
            spec_bodies=g_spec_bodies,
            solver_mod=solver_mod_qual,
        )
        chunks: list[str] = []
        # record decls first — spec abbrev signatures and function
        # signatures both name them
        for n, rty in mod_records.items():
            r_lines = [f"pub record {record_names[n]} : Type 0 where"]
            for f, fty in zip(rty.fields, rty.args):
                r_lines.append(
                    f"  pub {record_fields[n][f]} : {renderer._ty(fty)}"
                )
            chunks.append("\n".join(r_lines))
        # spec/lemma abbrevs next (deps-ordered) — every later decl may
        # apply them. A lemma registers its tactic entry after its own
        # proof renders, so only earlier lemmas are in scope for it.
        for d in spec_decls:
            s_used = {spec_abbrev_names[d.name], *lemma_proof_names.values(), *quals}
            s_params = {p.name: sanitize(p.name, s_used) for p in d.params}
            proof_name = (
                lemma_proof_names[d.name]
                if d.kind == SpecKind.LEMMA and d.proof is None
                else None
            )
            chunks.append(
                renderer.render_spec_decl(
                    d, spec_abbrev_names[d.name], proof_name, s_params
                )
            )
            if d.kind == SpecKind.LEMMA:
                if d.proof is not None:
                    renderer.ctx.lemmas.append(
                        (d.proof.decl, ref_mods[d.proof.path])
                    )
                else:
                    renderer.ctx.lemmas.append(
                        (lemma_proof_names[d.name], None)
                    )
        for unit in units:
            for fn in unit:
                antt_fn = antt_names[fn.name]
                for h in fn.loops:
                    # helper + spec must precede the function that calls them
                    h_used = {loop_names[h.id], loop_spec_names[h.id], *quals}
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
                        h_shadow_aux = {
                            j: shadow_aux_names[(h.id, j)] for j in h_shadows
                        }
                        h_folds = {
                            j: fold_names[(h.id, j)]
                            for j in range(len(h.accs))
                            if h.acc_ops[j] == "fold"
                        }
                        h_fold_chars = {
                            j: fold_char_names[(h.id, j)] for j in h_folds
                        }
                        h_used |= set(h_shadows.values())
                        for pair in h_shadow_aux.values():
                            h_used |= {n for n in pair if n}
                        h_used |= set(h_folds.values())
                        h_used |= set(h_fold_chars.values())
                        h_used |= {f.name for f in lensum_emit.get(h.id, ())}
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
                                h_shadows, h_shadow_aux, h_folds,
                                h_fold_chars, h_params,
                                lensum_emit.get(h.id, ()),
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

            if len(unit) == 1:
                fn = unit[0]
                antt_fn = antt_names[fn.name]
                fn_used = {antt_fn, *quals}
                if fn.name in rec_names:
                    w, ws, sz = rec_names[fn.name]
                    fn_used |= {w, ws, *sz}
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
            else:
                # mutual group: all members' names reserved before
                # binders are chosen so params can't shadow them in
                # the shared `mutual` blocks
                group_decls: set[str] = set()
                for fn in unit:
                    w, ws, sz = rec_names[fn.name]
                    group_decls |= {antt_names[fn.name], spec_names[fn.name], w, ws, *sz}
                g_params: dict[str, dict[str, str]] = {}
                fuel_names: dict[str, str] = {}
                for fn in unit:
                    fn_used = {antt_names[fn.name], *quals, *group_decls}
                    g_params[fn.name] = {p.name: sanitize(p.name, fn_used) for p in fn.params}
                    fuel_names[fn.name] = sanitize(
                        "k", {*g_params[fn.name].values(), *group_decls}
                    )
                worker_names = {fn.name: rec_names[fn.name][0] for fn in unit}
                worker_spec_names = {fn.name: rec_names[fn.name][1] for fn in unit}
                size_names = {fn.name: rec_names[fn.name][2] for fn in unit}
                chunks.append(
                    renderer.render_mutual_group(
                        unit, antt_names, spec_names, worker_names,
                        worker_spec_names, size_names, g_params, fuel_names,
                    )
                )
                for fn in unit:
                    for i, (cond, path) in enumerate(fn.asserts):
                        chunks.append(
                            renderer._assert_decl(
                                fn, assert_names[fn.name][i], cond, path, g_params[fn.name]
                            )
                        )
        imports = renderer.ctx.imports
        if any(
            k == solver_mod_qual or k.startswith("solver.") for k in imports
        ):
            solver_used = True
        if any(k.startswith("reals.") for k in imports):
            reals_used = True
        header = [
            f"-- Generated by PyAnTT from {_module_file(module)} — do not edit by hand."
        ]
        for mod in sorted(imports):
            names = ", ".join(sorted(imports[mod]))
            header.append(f"from {mod} use {names}")
        for m in sorted(renderer.ctx.mod_uses):
            header.append(f"use pyantt.{m}")
        files[f"src/{antt_mod}.antt"] = "\n".join(header) + "\n\n" + "\n".join(chunks)

    # Emit the solver-instances module + mount only when a decl actually
    # called a solver (`solver_used` — detected from the accumulated
    # imports), or in `--holes` manual mode where it is the hand-proof
    # tool. A mounted-but-missing `solver` lib would fail `antt check`
    # outright, so it is never emitted unused.
    solver_dir = Path(antt_home) / "lib" / "solver"
    solver_avail = (solver_dir / "antt-project.json").is_file()
    if solver_used or (holes and solver_avail):
        lib_mods.insert(0, solver_mod)
        files[f"src/{solver_mod}.antt"] = _SOLVER_Z

    files["src/Lib.antt"] = (
        "-- Generated by PyAnTT.\n" + "".join(f"pub mod {m}\n" for m in lib_mods)
    )
    mounts = {
        "std": str(Path(antt_home) / "lib"),
        "native": str(Path(antt_home) / "lib" / "native"),
    }
    if solver_used or (holes and solver_avail):
        mounts["solver"] = str(solver_dir)
    reals_dir = Path(antt_home) / "lib" / "reals"
    reals_avail = (reals_dir / "antt-project.json").is_file()
    if reals_used or (holes and reals_avail):
        mounts["reals"] = str(reals_dir)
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
