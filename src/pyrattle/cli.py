"""PyRattle command line interface."""

from __future__ import annotations

import sys
from pathlib import Path

import typer

from .errors import PyrattleError
from .verify import VerifyResult, emit_project, resolve_antt_bin, resolve_antt_home, verify

app = typer.Typer(
    name="pyrattle",
    help="Verify a small subset of Python through Anthropic's AnTT proof assistant.",
    no_args_is_help=True,
)


def _report_errors(paths: list[Path]) -> list[Path]:
    """Validate arguments, expanding directories to their ``*.py`` files."""
    files: list[Path] = []
    for p in paths:
        if p.is_dir():
            found = sorted(p.rglob("*.py"))
            if not found:
                raise PyrattleError(f"no .py files under {p}")
            files.extend(found)
        elif p.is_file() and p.suffix == ".py":
            files.append(p)
        elif p.is_file():
            raise PyrattleError(f"expected a .py file: {p}")
        else:
            raise PyrattleError(f"no such file: {p}")
    return files


@app.command()
def check(
    files: list[Path] = typer.Argument(..., help="Python files or directories to verify"),
    output: Path | None = typer.Option(
        None, "--output", "-o", help="Keep the generated AnTT project in this directory"
    ),
    antt_home: str | None = typer.Option(
        None, "--antt-home", help="Path to the antt repo root or its lib/ dir (or ANTT_HOME)"
    ),
    antt_bin: str | None = typer.Option(
        None, "--antt-bin", help="Path to the antt binary (or ANTT_BIN / PATH)"
    ),
    keep: bool = typer.Option(False, "--keep", help="Keep the temporary project dir and print its path"),
) -> None:
    """Parse, translate and check contracts with AnTT."""
    pyfiles = _report_errors(files)
    try:
        result = verify(
            [str(f) for f in pyfiles],
            outdir=output,
            antt_home=antt_home,
            antt_bin=antt_bin,
            keep=keep,
        )
    except PyrattleError as e:
        typer.echo(f"error: {e}", err=True)
        raise typer.Exit(code=2)

    if result.project_dir is not None:
        typer.echo(f"generated AnTT project: {result.project_dir}", err=True)
    if result.stdout:
        typer.echo(result.stdout)
    if result.stderr:
        typer.echo(result.stderr, err=True)
    if not result.functions:
        typer.echo("no contract-annotated functions found")
        raise typer.Exit(code=0)
    if result.returncode == 0:
        typer.echo(f"verified {len(result.functions)} function(s)")
        raise typer.Exit(code=0)
    typer.echo(f"verification failed (antt exit {result.returncode})", err=True)
    raise typer.Exit(code=result.returncode or 1)


@app.command()
def emit(
    files: list[Path] = typer.Argument(..., help="Python files to translate"),
    output: Path = typer.Option(..., "--output", "-o", help="Directory for the AnTT project"),
    antt_home: str | None = typer.Option(
        None, "--antt-home", help="Path to the antt repo root or its lib/ dir (or ANTT_HOME)"
    ),
) -> None:
    """Generate the AnTT project without running the checker."""
    pyfiles = _report_errors(files)
    try:
        from .frontend import parse_file
        from .verify import collect_functions

        functions = collect_functions([str(f) for f in pyfiles])
        home = resolve_antt_home(antt_home)
        project = emit_project(functions, output, home)
    except PyrattleError as e:
        typer.echo(f"error: {e}", err=True)
        raise typer.Exit(code=2)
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
        from .frontend import parse_file

        for f in pyfiles:
            for fn in parse_file(f):
                typer.echo(f"{fn.module}.py:{fn.loc.line if fn.loc else '?'} {fn.name}")
                typer.echo(f"  params: {[(p.name, p.ty.value) for p in fn.params]} -> {fn.return_ty.value}")
                typer.echo(f"  requires: {list(fn.requires) or '-'}")
                typer.echo(f"  ensures:  {list(fn.ensures) or '-'}")
                typer.echo(f"  body:     {fn.body}")
    except PyrattleError as e:
        typer.echo(f"error: {e}", err=True)
        raise typer.Exit(code=2)


def main() -> None:
    app()


if __name__ == "__main__":
    sys.exit(main())
