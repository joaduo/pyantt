"""External `.antt` references: `pa.antt` path resolution and library
mounts, plus the float-usage scan that decides whether `RattleIeee` is
mounted.
"""

from __future__ import annotations

import json
from pathlib import Path, PurePosixPath

from ..errors import PyanttError
from ..ir import (
    AnttRef,
    Expr,
    Function,
    LoopHelper,
    Sort,
    SpecDecl,
    Ty,
    WhileLoopHelper,
)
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
