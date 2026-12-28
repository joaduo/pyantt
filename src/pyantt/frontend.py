"""Python frontend: parse source, find @pyantt.contract functions, extract
signatures, contracts and bodies — all from the AST. The analyzed module is
never imported or executed.
"""

from __future__ import annotations

import ast
from pathlib import Path

from .body import BodyCompiler
from .contracts import ContractContext, annotation_ty, translate_contract, _translate
from .errors import Loc, PyanttError
from .ir import AnttRef, Expr, Function, Param, Signature, Sort, SpecDecl, Ty


def parse_file(path: str | Path) -> list[Function | SpecDecl]:
    """Parse one Python file and return its contract-annotated functions
    and `@pa.spec`/`@pa.lemma` declarations (module order preserved)."""
    path = Path(path)
    source = path.read_text(encoding="utf-8")
    try:
        tree = ast.parse(source, filename=str(path))
    except SyntaxError as e:
        raise PyanttError(f"cannot parse {path.name}: {e}", Loc(e.lineno or 0, e.offset or 0)) from e

    module_name = path.stem
    module_aliases, contract_names, spec_names, lemma_names, tactics_names = _pyantt_names(tree)
    imported = _imported_names(tree)
    # Record classes (`NamedTuple` / `@dataclass(frozen=True)`): usable
    # names map to `Ty`s, unusable ones to rejection messages.
    records = _record_types(tree)
    usable = {n: t for n, t in records.items() if isinstance(t, Ty)}

    top_level_ids = {id(n) for n in tree.body}
    for node in ast.walk(tree):
        if (
            isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
            and id(node) not in top_level_ids
            and (
                _contract_decorator(node, module_aliases, contract_names) is not None
                or _spec_decorator(node, module_aliases, spec_names, lemma_names) is not None
            )
        ):
            raise PyanttError(
                "@pyantt.contract/@pa.spec/@pa.lemma are only supported on "
                "module-level functions",
                Loc.from_node(node),
            )

    # `assert` only means something inside a contract body — reject it
    # anywhere else at module level.
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        for sub in ast.walk(node):
            if isinstance(sub, ast.Assert):
                raise PyanttError(
                    "`assert` is only supported inside @pyantt.contract functions",
                    Loc.from_node(sub),
                )

    # Signature pass: name + param/return types of every @pyantt.contract
    # function, so calls can be compiled regardless of definition order.
    sigs: dict[str, Signature] = {}
    for node in tree.body:
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        if _contract_decorator(node, module_aliases, contract_names) is not None:
            sigs[node.name] = _extract_signature(node, records)

    # Spec signature pass: emitted name -> params, so `name(args)` calls
    # in contracts/specs resolve regardless of definition order.
    spec_sigs: dict[str, tuple[Param, ...]] = {}
    for node in tree.body:
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        sd = _spec_decorator(node, module_aliases, spec_names, lemma_names)
        if sd is None:
            continue
        kind, deco = sd
        emitted, _ = _spec_kwargs(deco, kind, node.name)
        if emitted in spec_sigs:
            raise PyanttError(
                f"duplicate @pa.spec/@pa.lemma name `{emitted}`",
                Loc.from_node(node),
            )
        spec_sigs[emitted] = _spec_signature(node, kind, records)

    # Ordered pass over module level: `v = pa.var` aliases accumulate and
    # must precede the functions that use them.
    var_aliases: set[str] = set()
    decls: list[Function | SpecDecl] = []
    for node in tree.body:
        alias = _var_alias(node, module_aliases)
        if alias is not None:
            if alias in module_aliases:
                raise PyanttError(
                    f"alias `{alias}` conflicts with the pyantt module alias",
                    Loc.from_node(node),
                )
            var_aliases.add(alias)
            continue
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        deco = _contract_decorator(node, module_aliases, contract_names)
        if deco is not None:
            decls.append(
                _extract_function(
                    node, deco, module_name, module_aliases, frozenset(var_aliases),
                    sigs, spec_sigs, imported, tactics_names, path.parent,
                    records, usable,
                )
            )
            continue
        sd = _spec_decorator(node, module_aliases, spec_names, lemma_names)
        if sd is not None:
            kind, sdeco = sd
            decls.append(
                _extract_spec_decl(
                    node, kind, sdeco, module_name, module_aliases,
                    frozenset(var_aliases), spec_sigs, imported, path.parent,
                    records, usable,
                )
            )
    functions = [d for d in decls if isinstance(d, Function)]
    _check_call_cycles(functions)
    _check_spec_cycles([d for d in decls if isinstance(d, SpecDecl)])
    return decls


def _extract_signature(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    records: "dict[str, Ty | str]",
) -> Signature:
    """Name + parameter/return types only — no contracts, no body."""
    loc = Loc.from_node(node)
    positional = list(node.args.posonlyargs) + list(node.args.args)
    params = tuple(
        Param(
            arg.arg,
            annotation_ty(arg.annotation, f"parameter `{arg.arg}`", Loc.from_node(arg), records),
            Loc.from_node(arg),
        )
        for arg in positional
    )
    return_ty = annotation_ty(node.returns, f"return type of `{node.name}`", loc, records)
    return Signature(params, return_ty)


def _call_names(e: Expr, out: set[str]) -> None:
    if e.kind == "call":
        out.add(str(e.value))
    for c in e.children:
        _call_names(c, out)


def _check_call_cycles(functions: list[Function]) -> None:
    """Reject call-graph cycles of length >= 2 (self-loops are the
    `decreases`-measured recursion this stage supports)."""
    graph = {fn.name: fn.calls for fn in functions}
    locs = {fn.name: fn.loc for fn in functions}
    color: dict[str, int] = {}  # 1 = on stack, 2 = done
    stack: list[str] = []

    def dfs(n: str) -> None:
        color[n] = 1
        stack.append(n)
        for m in graph.get(n, ()):
            if m == n:
                continue  # self-recursion is allowed (carries `decreases`)
            c = color.get(m, 0)
            if c == 1:
                i = stack.index(m)
                raise PyanttError(
                    "mutual recursion is not supported: " + " -> ".join([*stack[i:], m]),
                    locs.get(m),
                )
            if c == 0:
                dfs(m)
        stack.pop()
        color[n] = 2

    for fn in functions:
        if color.get(fn.name, 0) == 0:
            dfs(fn.name)


def _var_alias(node: ast.stmt, module_aliases: frozenset[str]) -> str | None:
    """`v = pa.var` (or `v: _ = pa.var`) at module level -> alias name `v`."""
    if isinstance(node, ast.Assign) and len(node.targets) == 1:
        target, value = node.targets[0], node.value
    elif isinstance(node, ast.AnnAssign):
        target, value = node.target, node.value
    else:
        return None
    if not isinstance(target, ast.Name) or value is None:
        return None
    if (
        isinstance(value, ast.Attribute)
        and value.attr == "var"
        and isinstance(value.value, ast.Name)
        and value.value.id in module_aliases
    ):
        return target.id
    return None


def _pyantt_names(tree: ast.Module) -> tuple[
    frozenset[str], frozenset[str], frozenset[str], frozenset[str], frozenset[str]
]:
    """Names that refer to the pyantt module / its `contract`, `spec`,
    `lemma` and `tactics` attributes."""
    module_aliases: set[str] = set()
    contract_names: set[str] = set()
    spec_names: set[str] = set()
    lemma_names: set[str] = set()
    tactics_names: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "pyantt" or alias.name.startswith("pyantt."):
                    module_aliases.add(alias.asname or alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module == "pyantt":
            for alias in node.names:
                if alias.name == "contract":
                    contract_names.add(alias.asname or "contract")
                elif alias.name == "spec":
                    spec_names.add(alias.asname or "spec")
                elif alias.name == "lemma":
                    lemma_names.add(alias.asname or "lemma")
                elif alias.name == "tactics":
                    tactics_names.add(alias.asname or "tactics")
    return (
        frozenset(module_aliases), frozenset(contract_names),
        frozenset(spec_names), frozenset(lemma_names), frozenset(tactics_names),
    )


def _typing_names(
    tree: ast.Module,
) -> tuple[frozenset[str], frozenset[str], frozenset[str], frozenset[str]]:
    """Names that refer to `typing.NamedTuple` and `dataclasses.dataclass`.

    Returns (namedtuple names, `typing` module aliases, dataclass names,
    `dataclasses` module aliases) so class bases/decorators can be
    recognized syntactically — the module is never imported.
    """
    namedtuple_names: set[str] = set()
    typing_aliases: set[str] = set()
    dataclass_names: set[str] = set()
    dataclasses_aliases: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "typing":
                    typing_aliases.add(alias.asname or "typing")
                elif alias.name == "dataclasses":
                    dataclasses_aliases.add(alias.asname or "dataclasses")
        elif isinstance(node, ast.ImportFrom):
            if node.module == "typing":
                for alias in node.names:
                    if alias.name == "NamedTuple":
                        namedtuple_names.add(alias.asname or "NamedTuple")
            elif node.module == "dataclasses":
                for alias in node.names:
                    if alias.name == "dataclass":
                        dataclass_names.add(alias.asname or "dataclass")
    return (
        frozenset(namedtuple_names),
        frozenset(typing_aliases),
        frozenset(dataclass_names),
        frozenset(dataclasses_aliases),
    )


def _is_namedtuple_base(
    base: ast.expr, nt_names: frozenset[str], typing_aliases: frozenset[str]
) -> bool:
    if isinstance(base, ast.Name):
        return base.id in nt_names
    return (
        isinstance(base, ast.Attribute)
        and base.attr == "NamedTuple"
        and isinstance(base.value, ast.Name)
        and base.value.id in typing_aliases
    )


def _dataclass_decorator(
    node: ast.ClassDef,
    dc_names: frozenset[str],
    dc_aliases: frozenset[str],
) -> ast.expr | None:
    """The `dataclass`/`dataclasses.dataclass` decorator node if present
    (a call, or the bare decorator), else None."""
    for deco in node.decorator_list:
        target = deco.func if isinstance(deco, ast.Call) else deco
        if isinstance(target, ast.Name):
            if target.id in dc_names:
                return deco
        elif (
            isinstance(target, ast.Attribute)
            and target.attr == "dataclass"
            and isinstance(target.value, ast.Name)
            and target.value.id in dc_aliases
        ):
            return deco
    return None


def _collect_fields(
    node: ast.ClassDef,
    what: str,
    records: "dict[str, Ty | str]",
) -> "Ty | str":
    """`name: T` field annotations of a record class -> its `Ty`, or a
    rejection message when the class shape is out of scope (field
    defaults, `InitVar`). Field types may name records defined earlier
    in the file."""
    fields: list[str] = []
    tys: list[Ty] = []
    for st in node.body:
        if isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name):
            fname = st.target.id
            if st.value is not None:
                return (
                    f"{what} `{node.name}` field `{fname}` has a default "
                    "value — field defaults are not supported"
                )
            ann = st.annotation
            base = ann.value if isinstance(ann, ast.Subscript) else ann
            if isinstance(base, ast.Name) and base.id == "InitVar":
                return (
                    f"{what} `{node.name}` uses `InitVar` — only plain "
                    "annotated fields are supported"
                )
            if isinstance(base, ast.Name) and base.id == "ClassVar":
                continue  # a class variable, not a field
            tys.append(
                annotation_ty(
                    ann, f"field `{node.name}.{fname}`",
                    Loc.from_node(ann), records,
                )
            )
            fields.append(fname)
        elif isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
            continue  # docstring
        elif isinstance(st, (ast.Pass, ast.FunctionDef, ast.AsyncFunctionDef)):
            continue  # methods can't be called anyway; `pass` is a no-op
        elif isinstance(st, ast.Assign):
            continue  # unannotated class attribute — not a field
        else:
            return (
                f"{what} `{node.name}` has a member PyAnTT cannot read — "
                "record classes need plain `name: T` fields only"
            )
    if not fields:
        return f"{what} `{node.name}` has no annotated fields"
    if what == "NamedTuple":
        if len(fields) < 2:
            return (
                f"NamedTuple `{node.name}` has fewer than 2 fields — "
                "1-tuples are not supported"
            )
        return Ty.namedtuple(node.name, tuple(fields), *tys)
    return Ty.record(node.name, tuple(fields), *tys)


def _record_types(
    tree: ast.Module,
) -> "dict[str, Ty | str]":
    """Module-level record classes -> their `Ty`s (or rejection messages).

    `class X(NamedTuple)` maps onto the tuple sort (`×`); a
    `@dataclass(frozen=True)` class maps onto an AnTT `record`. Classes
    decorated `@dataclass` without a literal `frozen=True` (and records
    with field defaults/`InitVar`s) are kept as rejection entries so
    naming them in an annotation reports a clear error; unrelated class
    definitions are ignored.
    """
    nt_names, typing_aliases, dc_names, dc_aliases = _typing_names(tree)
    out: dict[str, Ty | str] = {}
    for node in tree.body:
        if not isinstance(node, ast.ClassDef):
            continue
        is_nt = any(
            _is_namedtuple_base(b, nt_names, typing_aliases) for b in node.bases
        )
        dc = _dataclass_decorator(node, dc_names, dc_aliases)
        if not is_nt and dc is None:
            continue
        if is_nt:
            if len(node.bases) != 1 or node.keywords:
                out[node.name] = (
                    f"NamedTuple `{node.name}`: multiple bases and class "
                    "keywords are not supported"
                )
            else:
                out[node.name] = _collect_fields(node, "NamedTuple", out)
            continue
        # a @dataclass-decorated class
        if not isinstance(dc, ast.Call):
            out[node.name] = (
                f"`@dataclass` on `{node.name}` is not supported — records "
                "must be immutable: write `@dataclass(frozen=True)`"
            )
            continue
        if dc.args:
            out[node.name] = (
                f"`@dataclass` on `{node.name}` takes keyword arguments "
                "only (`frozen=True`)"
            )
            continue
        frozen = False
        bad_kw: str | None = None
        for kw in dc.keywords:
            if kw.arg == "frozen":
                if isinstance(kw.value, ast.Constant) and kw.value.value is True:
                    frozen = True
                else:
                    bad_kw = (
                        f"`@dataclass` on `{node.name}` needs a literal "
                        "`frozen=True` — records must be immutable"
                    )
            else:
                bad_kw = (
                    f"`@dataclass` argument `{kw.arg}` on `{node.name}` is "
                    "not supported — only `frozen=True` is read"
                )
        if bad_kw is not None:
            out[node.name] = bad_kw
        elif not frozen:
            out[node.name] = (
                f"`@dataclass` on `{node.name}` is missing `frozen=True` — "
                "records must be immutable (mutation is out of scope)"
            )
        else:
            out[node.name] = _collect_fields(node, "dataclass", out)
    return out


def _imported_names(tree: ast.Module) -> frozenset[str]:
    """Names bound by non-pyantt `import`/`from … import …` — a contract
    call on one of these is a cross-module spec application."""
    out: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "pyantt" or alias.name.startswith("pyantt."):
                    continue
                out.add(alias.asname or alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.module == "pyantt":
                continue
            for alias in node.names:
                out.add(alias.asname or alias.name)
    return frozenset(out)


def _spec_decorator(
    fn: ast.FunctionDef | ast.AsyncFunctionDef,
    module_aliases: frozenset[str],
    spec_names: frozenset[str],
    lemma_names: frozenset[str],
) -> tuple[str, ast.expr] | None:
    """`(kind, decorator node)` when `fn` is decorated with
    `@pa.spec`/`@pa.lemma` (bare or called), else None."""
    for deco in fn.decorator_list:
        target = deco.func if isinstance(deco, ast.Call) else deco
        kind: str | None = None
        if isinstance(target, ast.Name):
            if target.id in spec_names:
                kind = "spec"
            elif target.id in lemma_names:
                kind = "lemma"
        elif (
            isinstance(target, ast.Attribute)
            and target.attr in ("spec", "lemma")
            and isinstance(target.value, ast.Name)
            and target.value.id in module_aliases
        ):
            kind = target.attr
        if kind is not None:
            return kind, deco
    return None


def _spec_kwargs(
    deco: ast.expr, kind: str, pyname: str
) -> tuple[str, str | None]:
    """`(emitted name, proof string or None)` from the decorator's
    `name=`/`proof=` kwargs (`proof=` is `@pa.lemma`-only)."""
    emitted = pyname
    proof: str | None = None
    if not isinstance(deco, ast.Call):
        return emitted, proof
    if deco.args:
        raise PyanttError(
            f"@pa.{kind} takes keyword arguments only (`name=`, `proof=`)",
            Loc.from_node(deco.args[0]),
        )
    for kw in deco.keywords:
        if kw.arg == "name":
            if not (isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str)):
                raise PyanttError("`name=` must be a string literal", Loc.from_node(kw))
            emitted = kw.value.value
            if not emitted.isidentifier():
                raise PyanttError(
                    f"`name=` must be a valid identifier — contracts apply it "
                    f"as `{emitted}(...)`",
                    Loc.from_node(kw),
                )
        elif kw.arg == "proof":
            if kind != "lemma":
                raise PyanttError("`proof=` is only valid on @pa.lemma", Loc.from_node(kw))
            if not (isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str)):
                raise PyanttError(
                    "`proof=` must be a string literal: `file.antt#decl`",
                    Loc.from_node(kw),
                )
            proof = kw.value.value
        else:
            raise PyanttError(
                f"unknown @pa.{kind} argument `{kw.arg}` (expected `name=`/`proof=`)",
                Loc.from_node(kw),
            )
    return emitted, proof


def _spec_signature(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    kind: str,
    records: "dict[str, Ty | str]",
) -> tuple[Param, ...]:
    """Parameter list of a spec/lemma — signature only, no body."""
    positional = list(node.args.posonlyargs) + list(node.args.args)
    return tuple(
        Param(
            arg.arg,
            annotation_ty(arg.annotation, f"parameter `{arg.arg}`", Loc.from_node(arg), records),
            Loc.from_node(arg),
        )
        for arg in positional
    )


def _extract_spec_decl(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    kind: str,
    deco: ast.expr,
    module_name: str,
    module_aliases: frozenset[str],
    var_aliases: frozenset[str],
    spec_sigs: dict[str, tuple[Param, ...]],
    imported: frozenset[str],
    base_dir: Path,
    records: "dict[str, Ty | str]",
    usable: dict[str, Ty],
) -> SpecDecl:
    """`@pa.spec`/`@pa.lemma` -> a SpecDecl: `return <prop>` parsed with
    the contract grammar."""
    loc = Loc.from_node(node)
    if isinstance(node, ast.AsyncFunctionDef):
        raise PyanttError("async functions are not supported", loc)
    for d in node.decorator_list:
        if d is not deco:
            raise PyanttError(
                f"unsupported decorator on `{node.name}`: only @pa.{kind} is allowed",
                Loc.from_node(d),
            )
    args = node.args
    if args.vararg or args.kwarg or args.kwonlyargs:
        raise PyanttError(
            "*args, **kwargs and keyword-only parameters are not supported", loc
        )
    if node.returns is not None:
        raise PyanttError(
            f"@pa.{kind} returns a proposition — remove the `->` return annotation",
            Loc.from_node(node.returns),
        )
    positional = list(args.posonlyargs) + list(args.args)
    params: dict[str, Ty] = {}
    param_list: list[Param] = []
    for arg in positional:
        if arg.arg == "result":
            raise PyanttError(
                "parameter name `result` is reserved (it is `pa.var.result` in contracts)",
                Loc.from_node(arg),
            )
        ty = annotation_ty(arg.annotation, f"parameter `{arg.arg}`", Loc.from_node(arg), records)
        params[arg.arg] = ty
        param_list.append(Param(arg.arg, ty, Loc.from_node(arg)))

    emitted, proof_str = _spec_kwargs(deco, kind, node.name)
    if emitted != node.name and not emitted.isidentifier():
        raise PyanttError(
            f"`name=` must be a valid identifier (got {emitted!r})", loc
        )

    # body: optional docstring then exactly one `return <proposition>`
    stmts = list(node.body)
    if (
        stmts
        and isinstance(stmts[0], ast.Expr)
        and isinstance(stmts[0].value, ast.Constant)
        and isinstance(stmts[0].value.value, str)
    ):
        stmts = stmts[1:]
    if (
        len(stmts) != 1
        or not isinstance(stmts[0], ast.Return)
        or stmts[0].value is None
    ):
        raise PyanttError(
            f"@pa.{kind} body must be a single `return <proposition>` statement",
            Loc.from_node(node),
        )
    ctx = ContractContext(
        params, Ty.BOOL, module_aliases, var_aliases, False, base_dir,
        specs=spec_sigs, imported=imported, in_spec=True, records=records,
    )
    body_ir = translate_contract(stmts[0].value, ctx)

    proof_ref: AnttRef | None = None
    if proof_str is not None:
        path_s, sep, decl_s = proof_str.partition("#")
        if not sep or not path_s.endswith(".antt") or not decl_s or "#" in decl_s:
            raise PyanttError(
                "`proof=` must be `file.antt#decl` — an existing declaration "
                "in an .antt file that proves the lemma",
                Loc.from_node(deco),
            )
        proof_ref = AnttRef(str((base_dir / path_s).resolve()), decl_s)

    deps: set[str] = set()
    _specref_names(body_ir, deps)
    return SpecDecl(
        name=emitted,
        kind=kind,
        params=tuple(param_list),
        body=body_ir,
        proof=proof_ref,
        deps=tuple(sorted(deps)),
        loc=loc,
        module=module_name,
        records=usable,
    )


def _specref_names(e: Expr, out: set[str]) -> None:
    if e.kind == "specref":
        out.add(str(e.value))
    for c in e.children:
        _specref_names(c, out)


def _check_spec_cycles(decls: list[SpecDecl]) -> None:
    """Spec applications form a dag — a spec may call another spec but
    never itself, directly or transitively (an `abbrev` cannot be
    recursive)."""
    graph = {d.name: d.deps for d in decls}
    locs = {d.name: d.loc for d in decls}
    color: dict[str, int] = {}
    stack: list[str] = []

    def dfs(n: str) -> None:
        color[n] = 1
        stack.append(n)
        for m in graph.get(n, ()):
            if m not in graph:
                continue  # application of a non-spec name can't happen (frontend rejects)
            if m == n or color.get(m) == 1:
                i = stack.index(m) if m in stack else len(stack)
                raise PyanttError(
                    "recursive @pa.spec/@pa.lemma applications are not supported: "
                    + " -> ".join([*stack[i:], m]),
                    locs.get(m),
                )
            if color.get(m, 0) == 0:
                dfs(m)
        stack.pop()
        color[n] = 2

    for d in decls:
        if color.get(d.name, 0) == 0:
            dfs(d.name)


def _is_contract_ref(node: ast.expr, module_aliases: frozenset[str], contract_names: frozenset[str]) -> bool:
    if isinstance(node, ast.Name):
        return node.id in contract_names
    return (
        isinstance(node, ast.Attribute)
        and node.attr == "contract"
        and isinstance(node.value, ast.Name)
        and node.value.id in module_aliases
    )


def _contract_decorator(
    fn: ast.FunctionDef | ast.AsyncFunctionDef,
    module_aliases: frozenset[str],
    contract_names: frozenset[str],
) -> ast.Call | None:
    for deco in fn.decorator_list:
        target = deco.func if isinstance(deco, ast.Call) else deco
        if _is_contract_ref(target, module_aliases, contract_names):
            if not isinstance(deco, ast.Call):
                raise PyanttError(
                    "@pyantt.contract must be called, e.g. @pyantt.contract(requires=..., ensures=...)",
                    Loc.from_node(deco),
                )
            return deco
    return None



def _extract_function(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    deco: ast.Call,
    module_name: str,
    module_aliases: frozenset[str],
    var_aliases: frozenset[str],
    symbols: dict[str, Signature],
    spec_sigs: dict[str, tuple[Param, ...]],
    imported: frozenset[str],
    tactics_names: frozenset[str],
    base_dir: Path,
    records: "dict[str, Ty | str]",
    usable: dict[str, Ty],
) -> Function:
    loc = Loc.from_node(node)
    if isinstance(node, ast.AsyncFunctionDef):
        raise PyanttError("async functions are not supported", loc)

    for d in node.decorator_list:
        if d is not deco:
            raise PyanttError(
                f"unsupported decorator on `{node.name}`: only @pyantt.contract is allowed",
                Loc.from_node(d),
            )

    args = node.args
    if args.vararg or args.kwarg or args.kwonlyargs:
        raise PyanttError(
            "*args, **kwargs and keyword-only parameters are not supported", loc
        )

    positional = list(args.posonlyargs) + list(args.args)
    params: dict[str, Ty] = {}
    param_list: list[Param] = []
    for arg in positional:
        if arg.arg == "result":
            raise PyanttError(
                "parameter name `result` is reserved (it is `pa.var.result` in contracts)",
                Loc.from_node(arg),
            )
        ty = annotation_ty(arg.annotation, f"parameter `{arg.arg}`", Loc.from_node(arg), records)
        params[arg.arg] = ty
        param_list.append(Param(arg.arg, ty, Loc.from_node(arg)))

    return_ty = annotation_ty(node.returns, f"return type of `{node.name}`", loc, records)

    requires_asts, ensures_asts, decreases_ast, tactics, invariant_items, measure_ast = (
        _contract_args(deco, module_aliases, tactics_names, loc)
    )

    decreases_ir: Expr | None = None
    if decreases_ast is not None:
        # `decreases` is a *value-level* contract expression (an int-sorted
        # measure over the parameters), not a clause — `in_requires=True`
        # rejects `pa.var.result`.
        ctx = ContractContext(
            params, return_ty, module_aliases, var_aliases, True, base_dir,
            specs=spec_sigs, imported=imported, records=records,
        )
        decreases_ir = _translate(decreases_ast, ctx)
        if decreases_ir.sort is not Sort.INT:
            raise PyanttError(
                f"`decreases` must be an int-sorted measure, got {decreases_ir.sort.value}",
                Loc.from_node(decreases_ast),
            )

    # `while` annotations: `invariants={label: prop}` matched to `while`
    # statements in source order; `measure=` is a bare expression (one
    # loop only) or a `{label: expr}` dict keyed by the same labels.
    while_specs: list[tuple[str, ast.expr, ast.expr | None]] = []
    if invariant_items:
        measure_map: dict[str, ast.expr] = {}
        if measure_ast is None:
            pass
        elif isinstance(measure_ast, ast.Dict):
            measure_map = _measure_map(measure_ast)
            labels = {l for l, _ in invariant_items}
            bad = [l for l in measure_map if l not in labels]
            if bad:
                raise PyanttError(
                    f"`measure=` names loop(s) {bad!r} with no matching "
                    "`invariants=` label",
                    Loc.from_node(measure_ast),
                )
        elif len(invariant_items) == 1:
            measure_map[invariant_items[0][0]] = measure_ast
        else:
            raise PyanttError(
                "`measure=` must be a dict `{label: <int expr>}` when the "
                "contract has several `while` loops",
                Loc.from_node(measure_ast),
            )
        while_specs = [(l, inv, measure_map.get(l)) for l, inv in invariant_items]
    elif measure_ast is not None:
        raise PyanttError(
            "`measure=` needs `invariants=` — a `while` loop is verified "
            "by its invariant plus a termination measure",
            Loc.from_node(measure_ast),
        )

    # Self-recursion is allowed when a measure is available: explicit
    # `decreases=`, or the auto-default first `int` parameter.
    allow_recursion = decreases_ir is not None or any(
        p.ty is Ty.INT for p in param_list
    )
    body_compiler = BodyCompiler(
        params, return_ty, symbols=symbols, self_name=node.name,
        allow_recursion=allow_recursion,
        while_specs=while_specs,
        contract_kwargs={
            "module_aliases": module_aliases,
            "var_aliases": var_aliases,
            "base_dir": base_dir,
            "specs": spec_sigs,
            "imported": imported,
            "records": records,
        },
        records=records,
    )
    body = body_compiler.compile(node.body)
    if body_compiler.while_index < len(while_specs):
        raise PyanttError(
            f"`invariants=` provides {len(while_specs)} loop(s) but "
            f"`{node.name}` contains {body_compiler.while_index} `while` "
            "statement(s) — labels match `while` statements in source order",
            loc,
        )

    requires_ir = _translate_clauses(
        requires_asts, params, return_ty, module_aliases, var_aliases,
        base_dir, spec_sigs, imported, records, in_requires=True,
    )
    ensures_ir = _translate_clauses(
        ensures_asts, params, return_ty, module_aliases, var_aliases,
        base_dir, spec_sigs, imported, records, in_requires=False,
    )

    calls: set[str] = set()
    _call_names(body, calls)
    for cond, path in body_compiler.asserts:
        _call_names(cond, calls)
        for test, _ in path:
            _call_names(test, calls)
    for helper in body_compiler.loop_helpers:
        for delta in getattr(helper, "deltas", ()):
            delta_calls: set[str] = set()
            _call_names(delta, delta_calls)
            if node.name in delta_calls:
                raise PyanttError(
                    "recursive calls inside `for` loop bodies are not supported "
                    "(the loop helper is emitted before the function)",
                    helper.loc,
                )
            calls |= delta_calls
    if node.name in calls and decreases_ir is None:
        # auto-default: the first `int` parameter is the measure
        first_int = next(p for p in param_list if p.ty is Ty.INT)
        decreases_ir = Expr.var(first_int.name, Ty.INT, loc=first_int.loc)
    if tactics is not None and node.name in calls:
        raise PyanttError(
            "`tactics=` is not supported on recursive functions — the "
            "generated induction hypotheses must stay in the tactic list",
            loc,
        )
    return Function(
        name=node.name,
        params=tuple(param_list),
        return_ty=return_ty,
        body=body,
        requires=requires_ir,
        ensures=ensures_ir,
        calls=tuple(sorted(calls)),
        loops=tuple(body_compiler.loop_helpers),
        decreases=decreases_ir,
        asserts=tuple(body_compiler.asserts),
        tactics=tactics,
        loc=loc,
        module=module_name,
        records=usable,
    )


def _translate_clauses(
    asts: list[ast.expr],
    params: dict[str, Ty],
    return_ty: Ty,
    module_aliases: frozenset[str],
    var_aliases: frozenset[str],
    base_dir: Path,
    spec_sigs: dict[str, tuple[Param, ...]],
    imported: frozenset[str],
    records: "dict[str, Ty | str]",
    *,
    in_requires: bool,
) -> tuple[Expr, ...]:
    """Translate clause ASTs to PROP IR, dropping vacuous `True` clauses."""
    out = []
    for expr in asts:
        ctx = ContractContext(
            params, return_ty, module_aliases, var_aliases, in_requires, base_dir,
            specs=spec_sigs, imported=imported, records=records,
        )
        clause = translate_contract(expr, ctx)
        if clause.kind == "pconst" and clause.value:
            continue  # `True` clause: vacuous
        out.append(clause)
    return tuple(out)


def _contract_args(
    deco: ast.Call,
    module_aliases: frozenset[str],
    tactics_names: frozenset[str],
    loc: Loc,
) -> tuple[
    list[ast.expr],
    list[ast.expr],
    ast.expr | None,
    str | None,
    list[tuple[str, ast.expr]],
    ast.expr | None,
]:
    """Collect requires/ensures clause expressions from the decorator call.

    Sources: `requires=`/`ensures=` kwargs (a tuple/list literal splits
    into clauses) and positional `pa.requires(...)`/`pa.ensures(...)`
    calls (each argument is one clause). `decreases=` is a single
    int-sorted measure expression (not a clause) for recursive functions.
    `tactics=` is a verbatim `first_of` argument list — a string literal
    or `pa.tactics("...", "...")` — replacing the default cascade in the
    function's spec proof. `invariants={label: prop}` names `while` loop
    invariants (matched to statements in source order); `measure=` is a
    single int-sorted expression (one `while`) or a `{label: expr}` dict
    keyed by the same labels — each is a contract expression, read from
    the AST, never evaluated.
    """
    requires_clauses: list[ast.expr] = []
    ensures_clauses: list[ast.expr] = []
    decreases: ast.expr | None = None
    tactics: str | None = None
    invariants: list[tuple[str, ast.expr]] | None = None
    measure: ast.expr | None = None
    for arg in deco.args:
        kind, exprs = _clause_call(arg, module_aliases)
        (requires_clauses if kind == "requires" else ensures_clauses).extend(exprs)
    for kw in deco.keywords:
        if kw.arg not in (
            "requires", "ensures", "decreases", "tactics",
            "invariants", "measure",
        ):
            raise PyanttError(
                f"unknown @pyantt.contract argument `{kw.arg}` (expected "
                "requires=/ensures=/decreases=/tactics=/invariants=/measure=)",
                Loc.from_node(kw),
            )
        if kw.arg == "decreases":
            if decreases is not None:
                raise PyanttError("duplicate `decreases=` argument", Loc.from_node(kw))
            if isinstance(kw.value, (ast.Tuple, ast.List)):
                raise PyanttError(
                    "`decreases` takes a single expression (a tuple of measures "
                    "is not supported yet)",
                    Loc.from_node(kw),
                )
            decreases = kw.value
            continue
        if kw.arg == "tactics":
            if tactics is not None:
                raise PyanttError("duplicate `tactics=` argument", Loc.from_node(kw))
            tactics = _parse_tactics(
                kw.value, module_aliases, tactics_names, Loc.from_node(kw)
            )
            continue
        if kw.arg == "invariants":
            if invariants is not None:
                raise PyanttError("duplicate `invariants=` argument", Loc.from_node(kw))
            invariants = _parse_invariants(kw.value, Loc.from_node(kw))
            continue
        if kw.arg == "measure":
            if measure is not None:
                raise PyanttError("duplicate `measure=` argument", Loc.from_node(kw))
            measure = kw.value
            continue
        target = requires_clauses if kw.arg == "requires" else ensures_clauses
        target.extend(_clause_exprs(kw.value, Loc.from_node(kw)))
    return requires_clauses, ensures_clauses, decreases, tactics, (
        invariants or []
    ), measure


def _label_keys(node: ast.Dict, what: str, loc: Loc) -> list[tuple[str, ast.expr]]:
    """`{label: expr}` dict literal -> ordered (label, expr) pairs."""
    if not node.keys:
        raise PyanttError(f"`{what}=` is an empty dict", loc)
    out: list[tuple[str, ast.expr]] = []
    for k, v in zip(node.keys, node.values):
        if not (isinstance(k, ast.Constant) and isinstance(k.value, str)):
            raise PyanttError(
                f"`{what}=` keys must be string literals (the `while` "
                "loop's label)",
                Loc.from_node(k) if k is not None else loc,
            )
        out.append((k.value, v))
    labels = [l for l, _ in out]
    if len(set(labels)) != len(labels):
        raise PyanttError(f"`{what}=` has duplicate loop labels", loc)
    return out


def _parse_invariants(value: ast.expr, loc: Loc) -> list[tuple[str, ast.expr]]:
    """`invariants={label: prop}` -> ordered (label, proposition-AST)
    pairs. Labels match `while` statements in source order. A tuple/
    list value is a multi-clause invariant — the conjunction of its
    elements, like top-level `requires=` splitting."""
    if not isinstance(value, ast.Dict):
        raise PyanttError(
            '`invariants=` must be a dict literal `{"<label>": <prop>}` — '
            "one entry per `while` statement, in source order",
            loc,
        )
    out = []
    for label, prop in _label_keys(value, "invariants", loc):
        if isinstance(prop, (ast.Tuple, ast.List)):
            prop = ast.copy_location(
                ast.BoolOp(op=ast.And(), values=list(prop.elts)), prop
            )
        out.append((label, prop))
    return out


def _measure_map(node: ast.Dict) -> dict[str, ast.expr]:
    """`measure={label: expr}` -> {label: expression-AST}."""
    return dict(_label_keys(node, "measure", Loc.from_node(node)))


_TACTICS_BANNED = set("\n\r\t;\"'`{}[]\\=")


def _parse_tactics(
    value: ast.expr,
    module_aliases: frozenset[str],
    tactics_names: frozenset[str],
    loc: Loc,
) -> str:
    """`tactics="omega (…), grind (…)"` or `tactics=pa.tactics("...", ...)`
    -> the verbatim `first_of` argument list text."""
    if isinstance(value, ast.Constant) and isinstance(value.value, str):
        text = value.value
    elif isinstance(value, ast.Call):
        func = value.func
        is_tactics = (
            isinstance(func, ast.Attribute)
            and func.attr == "tactics"
            and isinstance(func.value, ast.Name)
            and func.value.id in module_aliases
        ) or (
            isinstance(func, ast.Name) and func.id in tactics_names
        )
        if not is_tactics:
            raise PyanttError(
                "`tactics=` must be a string literal or `pa.tactics(\"...\")`",
                Loc.from_node(value),
            )
        if value.keywords:
            raise PyanttError(
                "`pa.tactics` takes positional string arguments only",
                Loc.from_node(value),
            )
        parts: list[str] = []
        for a in value.args:
            if not (isinstance(a, ast.Constant) and isinstance(a.value, str)):
                raise PyanttError(
                    "`pa.tactics` arguments must be string literals",
                    Loc.from_node(a),
                )
            parts.append(a.value)
        text = ", ".join(parts)
    else:
        raise PyanttError(
            "`tactics=` must be a string literal or `pa.tactics(\"...\")`",
            Loc.from_node(value),
        )
    text = text.strip()
    if not text:
        raise PyanttError("`tactics=` is an empty tactic list", loc)
    depth = 0
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                raise PyanttError("`tactics=` has unbalanced parentheses", loc)
        elif ch in _TACTICS_BANNED:
            raise PyanttError(
                f"`tactics=` contains a forbidden character {ch!r} — it is "
                "emitted verbatim into the .antt file",
                loc,
            )
    if depth != 0:
        raise PyanttError("`tactics=` has unbalanced parentheses", loc)
    if len(text) > 2000:
        raise PyanttError("`tactics=` is too long", loc)
    return text


def _clause_exprs(value: ast.expr, loc: Loc) -> list[ast.expr]:
    """A kwarg value: a tuple/list literal yields one clause per element."""
    if isinstance(value, (ast.Tuple, ast.List)):
        if not value.elts:
            raise PyanttError("empty clause tuple in @pyantt.contract", loc)
        return list(value.elts)
    return [value]


def _clause_call(arg: ast.expr, module_aliases: frozenset[str]) -> tuple[str, list[ast.expr]]:
    """A positional decorator arg: `pa.requires(e1, ...)` / `pa.ensures(e1, ...)`."""
    loc = Loc.from_node(arg)
    msg = (
        "positional @pyantt.contract arguments must be "
        "`pa.requires(...)` or `pa.ensures(...)` calls"
    )
    if not isinstance(arg, ast.Call):
        raise PyanttError(msg, loc)
    func = arg.func
    if not (
        isinstance(func, ast.Attribute)
        and func.attr in ("requires", "ensures")
        and isinstance(func.value, ast.Name)
        and func.value.id in module_aliases
    ):
        raise PyanttError(msg, loc)
    if arg.keywords:
        raise PyanttError(f"`pa.{func.attr}` takes only positional arguments", loc)
    if not arg.args:
        raise PyanttError(f"`pa.{func.attr}` takes at least one clause", loc)
    return func.attr, list(arg.args)
