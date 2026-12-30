"""`render_project`: orchestrate a checked package into `{relative
path: .antt text}` plus the `antt-project.json` mount file.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

from ..errors import PyanttError
from ..ir import (
    LOOP_ACC,
    LOOP_CAP,
    LOOP_ELEM,
    LOOP_FUEL,
    LOOP_REST,
    LOOP_SRC,
    CalleeRef,
    Function,
    ListLoopHelper,
    LoopHelper,
    Sort,
    SpecDecl,
    SpecKind,
    Ty,
    WhileLoopHelper,
)
from .mounts import (
    _decl_antt_refs,
    _ensure_lib_mounts,
    _find_ieee,
    _project_uses_float,
    _resolve_antt_ref,
)
from .names import (
    _RenderCtx,
    _SOLVER_Z,
    _antt_mod_name,
    _decl_frag,
    _module_file,
    sanitize,
)
from .renderer import _Renderer
from .sites import (
    _LensumFamily,
    _expr_key,
    _filter_guard,
    _group_call_paths,
    _len_eq1,
    _len_le1,
    _lensum_family,
    _topo_spec_decls,
    _topo_units,
)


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
