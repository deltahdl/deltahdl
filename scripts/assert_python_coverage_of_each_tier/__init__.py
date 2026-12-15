import ast
import json
import sys
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .outside_calls import (
    Function as FunctionNode, Imports, imported_names, outside_calls, own_nodes,
)

TIERS = ("unit", "integration")
MODULE_BODY = "<module>"

Report = Mapping[str, Any]


@dataclass(frozen=True)
class Function:
    path: str
    name: str
    lines: frozenset[int]
    outside: tuple[str, ...]


def tiers_of(function: Function) -> tuple[str, ...]:
    if function.name == MODULE_BODY:
        return TIERS
    return ("integration",) if function.outside else ("unit",)


def _first_line(statement: ast.stmt) -> int:
    decorators: list[ast.expr] = getattr(statement, "decorator_list", [])
    return min([statement.lineno, *(d.lineno for d in decorators)])


def _lines(body: Sequence[ast.stmt]) -> frozenset[int]:
    last = body[-1].end_lineno or body[-1].lineno
    return frozenset(range(_first_line(body[0]), last + 1))


def _functions_in(
    path: str, name: str, body: list[ast.stmt], imports: Imports,
) -> Iterator[Function]:
    nested = [node for node in own_nodes(body) if isinstance(node, FunctionNode)]
    inner = frozenset(line for node in nested for line in _lines(node.body))
    yield Function(
        path, name, _lines(body) - inner, tuple(outside_calls(body, imports)),
    )
    for node in sorted(nested, key=lambda n: n.lineno):
        scoped = node.name if name == MODULE_BODY else f"{name}.{node.name}"
        yield from _functions_in(path, scoped, node.body, imports)


def functions_of(sources: Mapping[str, str]) -> list[Function]:
    found: list[Function] = []
    for path, text in sorted(sources.items()):
        tree = ast.parse(text)
        if tree.body:
            found += _functions_in(path, MODULE_BODY, tree.body, imported_names(tree))
    return found


def _error(path: str, line: int, message: str) -> str:
    return f"::error file={path},line={line}::{message}"


def _missed_by_all(
    measured: Sequence[Mapping[str, Any]], what: str,
) -> list[tuple[int, ...]]:
    missed = [
        {tuple(entry) if isinstance(entry, list) else (entry,) for entry in m[what]}
        for m in measured
    ]
    return sorted(missed[0].intersection(*missed[1:]))


def gaps(function: Function, reports: Mapping[str, Report]) -> list[str]:
    tiers = [tier for tier in tiers_of(function) if tier in reports]
    named = " or ".join(tiers or tiers_of(function))
    first = min(function.lines)
    if not tiers:
        calls = ", ".join(function.outside) or "nothing outside the process"
        return [_error(
            function.path, first,
            f"{function.name} calls {calls}, so it is for the {named} tests to"
            f" reach, but the module has no {named} test",
        )]
    measured = [
        reports[tier]["files"][function.path] for tier in tiers
        if function.path in reports[tier]["files"]
    ]
    if not measured:
        return [_error(
            function.path, first,
            f"the {named} report leaves out the file, so no {named} test is"
            f" shown to reach {function.name}",
        )]
    return [
        _error(function.path, line,
               f"line {line} of {function.name} is reached by no {named} test")
        for (line,) in _missed_by_all(measured, "missing_lines")
        if line in function.lines
    ] + [
        _error(function.path, start,
               f"the branch from line {start} of {function.name} to"
               f" {f'line {end}' if end > 0 else 'its exit'} is taken by no"
               f" {named} test")
        for start, end in _missed_by_all(measured, "missing_branches")
        if start in function.lines
    ]


def stray_tests(tests: Iterable[str]) -> list[str]:
    return [
        f"::error file={path}::{path} is in neither the unit nor the"
        " integration directory, so no tier runs it"
        for path in tests if not set(Path(path).parts[:-1]) & set(TIERS)
    ]


def findings(
    sources: Mapping[str, str], tests: Iterable[str],
    reports: Mapping[str, Report],
) -> list[str]:
    functions = functions_of(sources)
    found = stray_tests(tests)
    for tiers in (*((tier,) for tier in TIERS), TIERS):
        group = [f for f in functions if tiers_of(f) == tiers]
        of_group = [gap for f in group for gap in gaps(f, reports)]
        print(f"{' or '.join(tiers)} tier: {len(group)} of {len(functions)}"
              f" bodies, {len(of_group)} findings")
        found += of_group
    if not functions:
        found.append("::error::the package holds no code")
    return found


def read_sources(package: str) -> dict[str, str]:
    return {
        str(path): path.read_text(encoding="utf-8")
        for path in sorted(Path(package).rglob("*.py"))
    }


def read_tests(directory: str) -> list[str]:
    return [str(path) for path in sorted(Path(directory).rglob("test_*.py"))]


def read_reports(directory: str) -> dict[str, Report]:
    return {
        path.stem: json.loads(path.read_text(encoding="utf-8"))
        for path in sorted(Path(directory).glob("*.json"))
    }


def main() -> int:
    argv = sys.argv[1:]
    if len(argv) != 3:
        print("usage: assert_python_coverage_of_each_tier <package directory>"
              " <tests directory> <directory of the tiers' coverage reports>")
        return 2
    package, tests, reports = argv
    found = findings(read_sources(package), read_tests(tests), read_reports(reports))
    for finding in found:
        print(finding)
    return 1 if found else 0
