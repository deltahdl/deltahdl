import json
import sys
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from .outside_calls import Position, bodies_reaching_outside, clang_query, relative_to
from .segments import CODE_REGION, Region, build_segments, line_counts

EXPANSION_REGION = 1
TIERS = ("unit", "integration")

Location = tuple[int, int]


@dataclass(frozen=True)
class Branch:
    path: str
    start: Location
    end: Location
    true_count: int
    false_count: int


@dataclass(frozen=True)
class Function:
    name: str
    path: str
    first: Location
    lines: Mapping[int, int]
    branches: tuple[Branch, ...]
    reaches_outside: bool


@dataclass(frozen=True)
class Totals:
    lines: int
    covered_lines: int
    branches: int
    covered_branches: int


@dataclass(frozen=True)
class Gap:
    path: str
    line: int
    column: int
    message: str


def _location(raw: Sequence[Any], at: int) -> Location:
    return int(raw[at]), int(raw[at + 1])


def _main_file(raw: Sequence[Sequence[Any]], files: int) -> int | None:
    expanded = {int(r[6]) for r in raw if int(r[7]) == EXPANSION_REGION}
    return next((i for i in range(files) if i not in expanded), None)


def read_function(
    raw: Mapping[str, Any], root: str, bodies: frozenset[Position],
) -> Function | None:
    paths = [relative_to(root, str(p)) for p in raw["filenames"]]
    main_file = _main_file(raw["regions"], len(paths))
    own = [
        Region(_location(r, 0), _location(r, 2), int(r[4]), int(r[7]))
        for r in raw["regions"] if int(r[5]) == main_file
    ]
    if main_file is None or not own:
        return None
    path = paths[main_file]
    return Function(
        name=str(raw["name"]),
        path=path,
        first=own[0].start,
        lines=line_counts(build_segments(own)),
        branches=tuple(
            Branch(paths[int(b[6])], _location(b, 0), _location(b, 2),
                   int(b[4]), int(b[5]))
            for b in raw["branches"]
        ),
        reaches_outside=any(
            r.kind == CODE_REGION and (path, *r.start) in bodies for r in own
        ),
    )


def group_instantiations(
    functions: Iterable[Function],
) -> dict[tuple[str, Location], list[Function]]:
    groups: dict[tuple[str, Location], list[Function]] = {}
    for function in functions:
        groups.setdefault((function.path, function.first), []).append(function)
    return groups


def _covered_sides(function: Function) -> int:
    return sum(
        (b.true_count > 0) + (b.false_count > 0) for b in function.branches
    )


def group_totals(group: Sequence[Function]) -> Totals:
    return Totals(
        lines=max(len(f.lines) for f in group),
        covered_lines=max(sum(1 for c in f.lines.values() if c) for f in group),
        branches=max(2 * len(f.branches) for f in group),
        covered_branches=max(_covered_sides(f) for f in group),
    )


def _add(a: Totals, b: Totals) -> Totals:
    return Totals(
        a.lines + b.lines, a.covered_lines + b.covered_lines,
        a.branches + b.branches, a.covered_branches + b.covered_branches,
    )


def file_totals(
    groups: Mapping[tuple[str, Location], Sequence[Function]],
) -> dict[str, Totals]:
    totals: dict[str, Totals] = {}
    for (path, _), group in groups.items():
        totals[path] = _add(totals.get(path, Totals(0, 0, 0, 0)), group_totals(group))
    return totals


def reported_totals(raw: Mapping[str, Any]) -> Totals:
    lines, branches = raw["summary"]["lines"], raw["summary"]["branches"]
    return Totals(
        int(lines["count"]), int(lines["covered"]),
        int(branches["count"]), int(branches["covered"]),
    )


def _describe(totals: Totals) -> str:
    return (
        f"{totals.lines} lines ({totals.covered_lines} covered) and "
        f"{totals.branches} branch outcomes ({totals.covered_branches} taken)"
    )


def disagreements(
    reported: Mapping[str, Totals], computed: Mapping[str, Totals],
) -> list[str]:
    return [
        f"::error file={path}::llvm-cov counts {_describe(totals)}, but this "
        f"script counts {_describe(computed.get(path, Totals(0, 0, 0, 0)))}"
        for path, totals in sorted(reported.items())
        if computed.get(path, Totals(0, 0, 0, 0)) != totals
    ]


def bare_name(name: str) -> str:
    return name.rsplit(";", 1)[-1].rsplit(":", 1)[-1]


def line_gaps(group: Sequence[Function], tier: str) -> list[Gap]:
    mapped = {line for f in group for line in f.lines}
    covered = {line for f in group for line, count in f.lines.items() if count}
    name = bare_name(group[0].name)
    return [
        Gap(group[0].path, line, 0,
            f"line {line} of {name} is reached by no {tier} test")
        for line in sorted(mapped - covered)
    ]


def branch_gaps(group: Sequence[Function], tier: str) -> list[Gap]:
    taken: dict[tuple[str, Location, Location], tuple[bool, bool]] = {}
    for branch in (b for f in group for b in f.branches):
        key = (branch.path, branch.start, branch.end)
        was_true, was_false = taken.get(key, (False, False))
        taken[key] = (was_true or branch.true_count > 0,
                      was_false or branch.false_count > 0)
    name = bare_name(group[0].name)
    return [
        Gap(path, start[0], start[1],
            f"the condition at {start[0]}:{start[1]} in {name} is never "
            f"{outcome} under the {tier} tests")
        for (path, start, _), sides in sorted(taken.items())
        for outcome, seen in zip(("true", "false"), sides)
        if not seen
    ]


def tier_gaps(
    groups: Mapping[tuple[str, Location], Sequence[Function]], tier: str,
) -> list[Gap]:
    outside = tier == "integration"
    return [
        gap
        for _, group in sorted(groups.items())
        if group[0].reaches_outside == outside
        for gap in line_gaps(group, tier) + branch_gaps(group, tier)
    ]


def annotation(gap: Gap) -> str:
    column = f",col={gap.column}" if gap.column else ""
    return f"::error file={gap.path},line={gap.line}{column}::{gap.message}"


def tier_size(
    groups: Mapping[tuple[str, Location], Sequence[Function]], tier: str,
) -> int:
    outside = tier == "integration"
    return sum(1 for g in groups.values() if g[0].reaches_outside == outside)


def judge(
    export: Mapping[str, Any], root: str, bodies: frozenset[Position], tier: str,
) -> list[str]:
    data = export["data"][0]
    reported = {
        relative_to(root, str(f["filename"])): reported_totals(f)
        for f in data["files"]
    }
    functions = (read_function(f, root, bodies) for f in data["functions"])
    groups = group_instantiations(
        f for f in functions if f is not None and f.path in reported
    )
    findings = disagreements(reported, file_totals(groups))
    findings += [annotation(gap) for gap in tier_gaps(groups, tier)]
    size = tier_size(groups, tier)
    if not reported:
        findings.append("::error::the coverage report lists no file")
    if not size:
        findings.append(f"::error::no function of the library is in the {tier} tier")
    print(f"{tier} tier: {size} functions of {len(groups)} in "
          f"{len(reported)} files, {len(findings)} findings")
    return findings


def main() -> int:
    argv = sys.argv[1:]
    if argv == ["query"]:
        print(clang_query(), end="")
        return 0
    if len(argv) != 3 or argv[0] not in TIERS:
        print("usage: assert_coverage_of_each_tier query | "
              "(unit | integration) <root> <clang-query output> "
              "< <llvm-cov export>")
        return 2
    tier, root, matches = argv
    with open(matches, encoding="utf-8") as lines:
        bodies = bodies_reaching_outside(root, lines)
    findings = judge(json.load(sys.stdin), root, bodies, tier)
    for finding in findings:
        print(finding)
    return 1 if findings else 0
