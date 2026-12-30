"""Emission-time naming: AnTT keyword avoidance, the surface-name ->
defining-module tables, identifier sanitization, and `_RenderCtx` — the
mutable state threaded through `_Renderer` while one module is emitted.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

from ..ir import (
    CalleeRef,
    Function,
    ListLoopHelper,
    LoopHelper,
    SpecDecl,
    WhileLoopHelper,
)
from .sites import _LensumFamily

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


def _decl_frag(name: str) -> str:
    """A decl-name fragment from a loop-variable label — `", ".join`
    tuple targets become `a_b`; empty -> `x`."""
    frag = re.sub(r"[^0-9A-Za-z]+", "_", name).strip("_")
    return frag or "x"


def _fresh(base: str, taken: set[str]) -> str:
    i = 1
    while f"{base}{i}" in taken:
        i += 1
    name = f"{base}{i}"
    taken.add(name)
    return name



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
