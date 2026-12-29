"""PyAnTT command line interface."""

from __future__ import annotations

import sys
from pathlib import Path

import typer

from .errors import PyanttError
from .verify import (
    VerifyResult,
    emit_project,
    resolve_antt_bin,
    resolve_antt_home,
    verify,
    verify_project,
)

app = typer.Typer(
    name="pyantt",
    help="Verify a small subset of Python through Anthropic's AnTT proof assistant.",
    no_args_is_help=True,
)


def _report_errors(paths: list[Path]) -> list[Path]:
    """Validate arguments — ``.py`` files and directories containing at
    least one — and return them unchanged (the checked-package root is
    decided in `verify.collect_functions`)."""
    out: list[Path] = []
    for p in paths:
        if p.is_dir():
            if not any(p.rglob("*.py")):
                raise PyanttError(f"no .py files under {p}")
        elif p.is_file() and p.suffix == ".py":
            pass
        elif p.is_file():
            raise PyanttError(f"expected a .py file: {p}")
        else:
            raise PyanttError(f"no such file: {p}")
        out.append(p)
    return out


def _fail(msg: str) -> None:
    typer.echo(f"error: {msg}", err=True)
    raise typer.Exit(code=2)


def _antt_args(
    allow_holes: bool,
    goals: bool,
    step_limit: int | None,
    jobs: int | None,
) -> list[str]:
    """Flags forwarded verbatim to `antt check`."""
    args: list[str] = []
    if allow_holes:
        args.append("--allow-holes")
    if goals:
        args.append("--goals")
    if step_limit is not None:
        args += ["--step-limit", str(step_limit)]
    if jobs is not None:
        args += ["-j", str(jobs)]
    return args


def _report(
    result: VerifyResult,
    project_mode: bool,
    warnings_as_errors: bool = False,
) -> None:
    if result.project_dir is not None:
        label = "AnTT project" if project_mode else "generated AnTT project"
        typer.echo(f"{label}: {result.project_dir}", err=True)
    for w in sorted(result.warnings, key=lambda w: (w.file, w.loc.line if w.loc else 0)):
        typer.echo(w.format(), err=True)
    if result.stdout:
        typer.echo(result.stdout)
    if result.stderr:
        typer.echo(result.stderr, err=True)
    if not project_mode and not result.functions:
        typer.echo("no contract-annotated functions found")
        raise typer.Exit(code=0)
    if result.returncode == 0:
        if warnings_as_errors and result.warnings:
            typer.echo(
                f"verification failed: {len(result.warnings)} semantic-delta "
                "warning(s) (--warnings-as-errors)",
                err=True,
            )
            raise typer.Exit(code=1)
        typer.echo("check passed" if project_mode else f"verified {len(result.functions)} function(s)")
        raise typer.Exit(code=0)
    typer.echo(f"verification failed (antt exit {result.returncode})", err=True)
    raise typer.Exit(code=result.returncode or 1)


@app.command()
def check(
    files: list[Path] | None = typer.Argument(
        None, help="Python files or directories to verify"
    ),
    output: Path | None = typer.Option(
        None, "--output", "-o", help="Keep the generated AnTT project in this directory"
    ),
    project: Path | None = typer.Option(
        None,
        "--project",
        help="Check an already-emitted (possibly hand-edited) AnTT project dir "
        "instead of Python files; no regeneration, so edits survive",
    ),
    antt_home: str | None = typer.Option(
        None, "--antt-home", help="Path to the antt repo root or its lib/ dir (or ANTT_HOME)"
    ),
    antt_bin: str | None = typer.Option(
        None, "--antt-bin", help="Path to the antt binary (or ANTT_BIN / PATH)"
    ),
    keep: bool = typer.Option(False, "--keep", help="Keep the temporary project dir and print its path"),
    holes: bool = typer.Option(
        False,
        "--holes",
        help="Emit every spec proof as a named hole ?<spec> (all-manual mode; "
        "check with --allow-holes or fill them in)",
    ),
    allow_holes: bool = typer.Option(
        False,
        "--allow-holes",
        help="Forward --allow-holes: admit declarations containing ?holes by signature",
    ),
    goals: bool = typer.Option(
        False, "--goals", help="Forward --goals: print each hole's goal and context"
    ),
    step_limit: int | None = typer.Option(
        None, "--step-limit", help="Forward --step-limit N to antt check"
    ),
    jobs: int | None = typer.Option(
        None, "-j", "--jobs", help="Forward -j N (parallel checking) to antt check"
    ),
    warnings_as_errors: bool = typer.Option(
        False,
        "--warnings-as-errors",
        help="Fail (exit 1) when semantic-delta warnings were collected",
    ),
) -> None:
    """Parse, translate and check contracts with AnTT."""
    antt_args = _antt_args(allow_holes, goals, step_limit, jobs)
    if project is not None:
        if files:
            _fail("--project cannot be combined with file arguments")
        if output is not None:
            _fail("--project cannot be combined with --output")
        if holes:
            _fail("--holes only affects emission; with --project nothing is emitted")
        try:
            result = verify_project(
                project, antt_home=antt_home, antt_bin=antt_bin, antt_args=antt_args
            )
        except PyanttError as e:
            _fail(str(e))
        _report(result, project_mode=True, warnings_as_errors=warnings_as_errors)
        return

    if not files:
        _fail("no input files (or check an emitted project with --project DIR)")
    pyfiles = _report_errors(files or [])
    try:
        result = verify(
            [str(f) for f in pyfiles],
            outdir=output,
            antt_home=antt_home,
            antt_bin=antt_bin,
            keep=keep,
            holes=holes,
            antt_args=antt_args,
        )
    except PyanttError as e:
        _fail(str(e))
    _report(result, project_mode=False, warnings_as_errors=warnings_as_errors)


@app.command()
def emit(
    files: list[Path] = typer.Argument(..., help="Python files to translate"),
    output: Path = typer.Option(..., "--output", "-o", help="Directory for the AnTT project"),
    antt_home: str | None = typer.Option(
        None, "--antt-home", help="Path to the antt repo root or its lib/ dir (or ANTT_HOME)"
    ),
    holes: bool = typer.Option(
        False,
        "--holes",
        help="Emit every spec proof as a named hole ?<spec> (all-manual mode)",
    ),
) -> None:
    """Generate the AnTT project without running the checker."""
    pyfiles = _report_errors(files)
    try:
        from .verify import collect_functions
        from .warnings import Warnings

        warnings = Warnings()
        functions = collect_functions(pyfiles, warnings=warnings)
        home = resolve_antt_home(antt_home)
        project = emit_project(functions, output, home, holes=holes)
    except PyanttError as e:
        typer.echo(f"error: {e}", err=True)
        raise typer.Exit(code=2)
    for w in sorted(warnings.items, key=lambda w: (w.file, w.loc.line if w.loc else 0)):
        typer.echo(w.format(), err=True)
    typer.echo(f"wrote AnTT project to {project}")
    if functions:
        typer.echo(f"{len(functions)} function(s); run `antt check {project}` to verify")


@app.command()
def show(
    files: list[Path] = typer.Argument(..., help="Python files to parse"),
) -> None:
    """Print the verification IR for contract-annotated functions (debug)."""
    pyfiles = _report_errors(files)
    try:
        from .ir import SpecDecl
        from .verify import collect_functions

        for fn in collect_functions(pyfiles):
            if isinstance(fn, SpecDecl):
                typer.echo(
                    f"{fn.module}.py:{fn.loc.line if fn.loc else '?'} "
                    f"@pa.{fn.kind} {fn.name}"
                )
                typer.echo(f"  params: {[(p.name, p.ty.value) for p in fn.params]}")
                if fn.proof is not None:
                    typer.echo(f"  proof:  {fn.proof.path}#{fn.proof.decl}")
                typer.echo(f"  body:   {fn.body}")
                continue
            typer.echo(f"{fn.module}.py:{fn.loc.line if fn.loc else '?'} {fn.name}")
            typer.echo(f"  params: {[(p.name, p.ty.value) for p in fn.params]} -> {fn.return_ty.value}")
            typer.echo(f"  requires: {list(fn.requires) or '-'}")
            typer.echo(f"  ensures:  {list(fn.ensures) or '-'}")
            typer.echo(f"  loops:    {[h.id for h in fn.loops] or '-'}")
            if fn.tactics is not None:
                typer.echo(f"  tactics:  {fn.tactics}")
            typer.echo(f"  body:     {fn.body}")
    except PyanttError as e:
        typer.echo(f"error: {e}", err=True)
        raise typer.Exit(code=2)


@app.command()
def antt_info(
    antt_home: str | None = typer.Option(
        None, "--antt-home", help="Path to the antt repo root or its lib/ dir (or ANTT_HOME)"
    ),
    antt_bin: str | None = typer.Option(
        None, "--antt-bin", help="Path to the antt binary (or ANTT_BIN / PATH)"
    ),
) -> None:
    """Show which AnTT installation `check` would use."""
    from .verify import _bundled_dir, _pkg_native_dir

    try:
        home = resolve_antt_home(antt_home)
        typer.echo(f"ANTT_HOME: {home}")
    except PyanttError as e:
        typer.echo(f"ANTT_HOME: unresolved ({e})", err=True)
    try:
        typer.echo(f"binary:    {resolve_antt_bin(antt_bin)}")
    except PyanttError as e:
        typer.echo(f"binary:    unresolved ({e})", err=True)
    for label, d in (("vendored", _pkg_native_dir()), ("bundled", _bundled_dir())):
        rev = d / "REVISION"
        if (d / "lib" / "antt-project.json").is_file():
            typer.echo(f"{label}: {d} ({rev.read_text().strip().replace(chr(10), ', ') if rev.is_file() else 'no REVISION'})")


def main() -> None:
    app()


if __name__ == "__main__":
    sys.exit(main())
