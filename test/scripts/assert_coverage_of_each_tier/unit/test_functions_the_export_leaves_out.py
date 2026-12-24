import pytest

from assert_coverage_of_each_tier import Exports, judge

from .exports import (
    A_CPP,
    LOAD,
    LOAD_BODY,
    PURE,
    ROOT,
    export,
    file_entry,
    function,
    library,
    region,
)

BODIES = frozenset({LOAD_BODY})
COUNT = function("_ZNK5delta6Engine5CountEv", ["src/b.h"], [region((7, 30, 9, 4), 0)])
TOTAL = function("_ZNK5delta6Engine5TotalEv", ["src/b.h"], [region((20, 30, 22, 4), 0)])
B_H = file_entry("src/b.h", (6, 0), (0, 0))
REPORT = export([A_CPP], [LOAD, PURE])
LEFT_OUT_COUNT = Exports(REPORT, export([A_CPP, B_H], [LOAD, PURE, COUNT]))
KEPT = library(LOAD, PURE, COUNT, TOTAL)
PURE_BRANCH = (
    "::error file=src/a.cpp,line=2,col=7::the condition at 2:7 in "
    "_ZN12_GLOBAL__N_14PureEv is never false under the unit tests [src/a.cpp]"
)


def left_out(path: str, line: int, name: str, tier: str) -> str:
    return (
        f"::error file={path},line={line}::the {tier} export leaves out "
        f"{name}, which the coverage mapping holds, so no {tier} test is "
        f"shown to reach it; llvm-cov leaves out a function the binary maps "
        f"but never compiles when the profile counts another binary's copy "
        f"of it [{path}]"
    )


def test_a_function_the_export_leaves_out_is_a_finding_of_its_tier() -> None:
    assert judge(LEFT_OUT_COUNT, ROOT, BODIES, KEPT, "unit") == [
        PURE_BRANCH,
        left_out("src/b.h", 7, "_ZNK5delta6Engine5CountEv", "unit"),
    ]


def test_a_function_the_export_leaves_out_is_no_finding_of_another_tier() -> None:
    assert judge(LEFT_OUT_COUNT, ROOT, BODIES, KEPT, "integration") == [
        f"::error file=src/a.cpp,line={n}::line {n} of _ZN5delta4LoadEv is "
        "reached by no integration test [src/a.cpp]"
        for n in (10, 11, 12)
    ]


def test_a_function_reaching_outside_the_export_leaves_out_is_an_integration_finding(
) -> None:
    assert left_out("src/a.cpp", 10, "_ZN5delta4LoadEv", "integration") in judge(
        Exports(export([file_entry("src/a.cpp", (3, 3), (2, 1))], [PURE]), REPORT),
        ROOT, BODIES, KEPT, "integration",
    )


def test_every_function_of_the_e2e_tier_the_export_leaves_out_is_a_finding() -> None:
    assert judge(LEFT_OUT_COUNT, ROOT, BODIES, KEPT, "e2e")[-1] == left_out(
        "src/b.h", 7, "_ZNK5delta6Engine5CountEv", "e2e",
    )


def test_the_functions_the_export_leaves_out_are_reported_in_file_order() -> None:
    assert judge(
        Exports(REPORT, export([A_CPP, B_H], [TOTAL, LOAD, COUNT, PURE])),
        ROOT, BODIES, KEPT, "unit",
    )[1:] == [
        left_out("src/b.h", 7, "_ZNK5delta6Engine5CountEv", "unit"),
        left_out("src/b.h", 20, "_ZNK5delta6Engine5TotalEv", "unit"),
    ]


def test_a_left_out_function_of_a_file_the_mapping_export_omits_is_not_judged(
) -> None:
    assert judge(Exports(REPORT, export([A_CPP], [LOAD, PURE, COUNT])), ROOT,
                 BODIES, KEPT, "unit") == [PURE_BRANCH]


def test_a_left_out_function_without_a_region_of_its_own_is_not_judged() -> None:
    assert judge(Exports(REPORT, export([A_CPP], [
        LOAD, PURE, function("_Z1fv", ["src/a.cpp"], []),
    ])), ROOT, BODIES, KEPT, "unit") == [PURE_BRANCH]


def test_the_summary_counts_the_functions_the_export_leaves_out(
    capsys: pytest.CaptureFixture[str],
) -> None:
    judge(LEFT_OUT_COUNT, ROOT, BODIES, KEPT, "unit")
    assert capsys.readouterr().out == (
        "unit tier: 1 functions of 2 in 1 files, 1 more the export leaves "
        "out, 2 findings\n"
    )
