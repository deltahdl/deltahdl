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
REPORT = export([A_CPP], [LOAD, PURE])
EXPORTS = Exports(REPORT, REPORT)
THIRD_PARTY = function("_Z1gv", ["third_party/g.cpp"], [region((1, 1, 2, 2), 0)])
KEPT = library(LOAD, PURE, THIRD_PARTY)


def test_the_unit_tier_annotates_what_no_unit_test_reaches() -> None:
    assert judge(EXPORTS, ROOT, BODIES, KEPT, "unit") == [
        "::error file=src/a.cpp,line=2,col=7::the condition at 2:7 in "
        "_ZN12_GLOBAL__N_14PureEv is never false under the unit tests [src/a.cpp]",
    ]


def test_the_integration_tier_annotates_what_no_integration_test_reaches() -> None:
    assert judge(EXPORTS, ROOT, BODIES, KEPT, "integration") == [
        f"::error file=src/a.cpp,line={n}::line {n} of _ZN5delta4LoadEv is "
        "reached by no integration test [src/a.cpp]"
        for n in (10, 11, 12)
    ]


def test_the_judgement_is_summarized(capsys: pytest.CaptureFixture[str]) -> None:
    judge(EXPORTS, ROOT, BODIES, KEPT, "unit")
    assert capsys.readouterr().out == (
        "unit tier: 1 functions of 2 in 1 files, 0 more the export leaves "
        "out, 1 findings\n"
    )


def test_a_function_of_a_file_the_report_leaves_out_is_not_judged() -> None:
    report = export([A_CPP], [LOAD, PURE, THIRD_PARTY])
    assert len(judge(Exports(report, report), ROOT, BODIES, KEPT, "unit")) == 1


def test_totals_llvm_cov_disputes_are_findings() -> None:
    assert judge(Exports(export(
        [file_entry("src/a.cpp", (7, 3), (2, 1))], [LOAD, PURE],
    ), REPORT), ROOT, BODIES, KEPT, "unit")[0].startswith(
        "::error file=src/a.cpp::llvm-cov counts 7 lines (3 covered)"
    )


def test_an_empty_report_is_a_finding() -> None:
    assert judge(Exports(export([], []), export([], [])), ROOT, BODIES, KEPT,
                 "unit") == [
        "::error::the coverage report lists no file",
        "::error::no function the report lists is in the unit tier",
    ]
