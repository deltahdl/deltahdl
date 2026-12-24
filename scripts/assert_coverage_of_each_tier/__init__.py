import json
import sys
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .coverage_mapping import (
    COVFUN,
    mapped_branches,
    mapping_of,
    records,
    section_contents,
)
from .outside_calls import Position, bodies_reaching_outside, clang_query, relative_to
from .segments import CODE_REGION, Region, build_segments, line_counts

EXPANSION_REGION = 1
TIERS_THE_SORT_DIVIDES = ("unit", "integration")
TIER_OF_EVERY_FUNCTION = "e2e"

Location = tuple[int, int]


@dataclass(frozen=True)
class Branch:
    path: str
    start: Location
    end: Location
    true_count: int
    false_count: int
    true_folded: bool
    false_folded: bool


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
class Exports:
    profiled: Mapping[str, Any]
    mapped: Mapping[str, Any]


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


def _branches(
    raw: Mapping[str, Any], kept: Mapping[int, bytes], paths: Sequence[str],
) -> tuple[Branch, ...]:
    name = str(raw["name"])
    mapped = mapped_branches(mapping_of(kept, name, str(raw["filenames"][0])))
    exported = [(int(b[6]), _location(b, 0), _location(b, 2)) for b in raw["branches"]]
    if [(m.file_id, m.start, m.end) for m in mapped] != exported:
        raise ValueError(
            f"the binary maps the branches of {name} elsewhere than the "
            f"export lists them, at {exported}"
        )
    return tuple(
        Branch(paths[m.file_id], m.start, m.end, int(b[4]), int(b[5]),
               m.true_folded, m.false_folded)
        for m, b in zip(mapped, raw["branches"])
    )


def read_function(
    raw: Mapping[str, Any], root: str, bodies: frozenset[Position],
    kept: Mapping[int, bytes],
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
        branches=_branches(raw, kept, paths),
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


def _sides(branch: Branch) -> list[int]:
    return [
        count
        for count, folded in ((branch.true_count, branch.true_folded),
                              (branch.false_count, branch.false_folded))
        if not folded
    ]


def _counted_sides(function: Function) -> int:
    return sum(len(_sides(b)) for b in function.branches)


def _covered_sides(function: Function) -> int:
    return sum(c > 0 for b in function.branches for c in _sides(b))


def group_totals(group: Sequence[Function]) -> Totals:
    return Totals(
        lines=max(len(f.lines) for f in group),
        covered_lines=max(sum(1 for c in f.lines.values() if c) for f in group),
        branches=max(_counted_sides(f) for f in group),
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


def _seen(was: bool | None, count: int, folded: bool) -> bool | None:
    return was if folded else bool(was) or count > 0


def branch_gaps(group: Sequence[Function], tier: str) -> list[Gap]:
    taken: dict[tuple[str, Location, Location], tuple[bool | None, bool | None]] = {}
    for branch in (b for f in group for b in f.branches):
        key = (branch.path, branch.start, branch.end)
        was_true, was_false = taken.get(key, (None, None))
        taken[key] = (_seen(was_true, branch.true_count, branch.true_folded),
                      _seen(was_false, branch.false_count, branch.false_folded))
    name = bare_name(group[0].name)
    return [
        Gap(path, start[0], start[1],
            f"the condition at {start[0]}:{start[1]} in {name} is never "
            f"{outcome} under the {tier} tests")
        for (path, start, _), sides in sorted(taken.items())
        for outcome, seen in zip(("true", "false"), sides)
        if seen is False
    ]


def in_tier(function: Function, tier: str) -> bool:
    if tier == TIER_OF_EVERY_FUNCTION:
        return True
    return function.reaches_outside == (tier == "integration")


def tier_gaps(
    groups: Mapping[tuple[str, Location], Sequence[Function]], tier: str,
) -> list[Gap]:
    return [
        gap
        for _, group in sorted(groups.items())
        if in_tier(group[0], tier)
        for gap in line_gaps(group, tier) + branch_gaps(group, tier)
    ]


def _identity(raw: Mapping[str, Any]) -> tuple[str, tuple[str, ...]]:
    return str(raw["name"]), tuple(str(p) for p in raw["filenames"])


def functions_the_export_leaves_out(
    exports: Exports, root: str, bodies: frozenset[Position],
    kept: Mapping[int, bytes],
) -> list[Function]:
    data = exports.mapped["data"][0]
    files = {relative_to(root, str(f["filename"])) for f in data["files"]}
    listed = {_identity(f) for f in exports.profiled["data"][0]["functions"]}
    functions = (
        read_function(f, root, bodies, kept)
        for f in data["functions"] if _identity(f) not in listed
    )
    return sorted(
        (f for f in functions if f is not None and f.path in files),
        key=lambda f: (f.path, f.first, f.name),
    )


def left_out_gap(function: Function, tier: str) -> Gap:
    return Gap(
        function.path, function.first[0], 0,
        f"the {tier} export leaves out {bare_name(function.name)}, which the "
        f"coverage mapping holds, so no {tier} test is shown to reach it; "
        "llvm-cov leaves out a function the binary maps but never compiles "
        "when the profile counts another binary's copy of it",
    )


def annotation(gap: Gap) -> str:
    column = f",col={gap.column}" if gap.column else ""
    return (f"::error file={gap.path},line={gap.line}{column}::{gap.message} "
            f"[{gap.path}]")


def tier_size(
    groups: Mapping[tuple[str, Location], Sequence[Function]], tier: str,
) -> int:
    return sum(1 for g in groups.values() if in_tier(g[0], tier))


def judge(
    exports: Exports, root: str, bodies: frozenset[Position],
    kept: Mapping[int, bytes], tier: str,
) -> list[str]:
    data = exports.profiled["data"][0]
    reported = {
        relative_to(root, str(f["filename"])): reported_totals(f)
        for f in data["files"]
    }
    functions = (read_function(f, root, bodies, kept) for f in data["functions"])
    groups = group_instantiations(
        f for f in functions if f is not None and f.path in reported
    )
    findings = disagreements(reported, file_totals(groups))
    findings += [annotation(gap) for gap in tier_gaps(groups, tier)]
    left_out = [
        f for f in functions_the_export_leaves_out(exports, root, bodies, kept)
        if in_tier(f, tier)
    ]
    findings += [annotation(left_out_gap(f, tier)) for f in left_out]
    size = tier_size(groups, tier)
    if not reported:
        findings.append("::error::the coverage report lists no file")
    if not size:
        findings.append(f"::error::no function the report lists is in the {tier} tier")
    print(f"{tier} tier: {size} functions of {len(groups)} in "
          f"{len(reported)} files, {len(left_out)} more the export leaves "
          f"out, {len(findings)} findings")
    return findings


def read_bodies(root: str, matches: str) -> frozenset[Position]:
    with open(matches, encoding="utf-8") as lines:
        return bodies_reaching_outside(root, lines)


def read_records(binary: str) -> Mapping[int, bytes]:
    return records(section_contents(Path(binary).read_bytes(), COVFUN))


def read_exports(mapping_export: str) -> Exports:
    with open(mapping_export, encoding="utf-8") as mapped:
        return Exports(json.load(sys.stdin), json.load(mapped))


def main() -> int:
    argv = sys.argv[1:]
    if argv == ["query"]:
        print(clang_query(), end="")
        return 0
    bodies: frozenset[Position] = frozenset()
    if len(argv) == 4 and argv[0] == TIER_OF_EVERY_FUNCTION:
        tier, root, binary, mapping_export = argv
    elif len(argv) == 5 and argv[0] in TIERS_THE_SORT_DIVIDES:
        tier, root, matches, binary, mapping_export = argv
        bodies = read_bodies(root, matches)
    else:
        print("usage: assert_coverage_of_each_tier query | "
              "(unit | integration) <root> <clang-query output> <library> "
              "<llvm-cov export --empty-profile> < <llvm-cov export> | "
              "e2e <root> <program> <llvm-cov export --empty-profile> "
              "< <llvm-cov export>")
        return 2
    findings = judge(
        read_exports(mapping_export), root, bodies, read_records(binary), tier,
    )
    for finding in findings:
        print(finding)
    return 1 if findings else 0
