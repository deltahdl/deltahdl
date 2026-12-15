from collections.abc import Callable
from unittest.mock import patch

import pytest

import assert_tests_are_in_their_tier

from .strace_lines import OPEN_A_FILE, START_DELTAHDL, case_lines, ran

Runner = Callable[[list[str], list[str]], int]


def test_filter_prints_the_calls_to_trace(
    run_main: Runner, capsys: pytest.CaptureFixture[str],
) -> None:
    run_main(["filter"], [])
    assert capsys.readouterr().out.startswith("write,open,openat,")


def test_an_unknown_tier_answers_two(run_main: Runner) -> None:
    assert run_main(["system", "t.cpp"], []) == 2


def test_a_unit_binary_in_process_answers_zero(run_main: Runner) -> None:
    assert run_main(["unit", "t.cpp"], case_lines("S.A")) == 0


def test_a_unit_binary_calling_outside_answers_one(run_main: Runner) -> None:
    assert run_main(["unit", "t.cpp"], case_lines("S.A", OPEN_A_FILE)) == 1


def test_an_e2e_suite_starting_deltahdl_answers_zero(run_main: Runner) -> None:
    lines = case_lines("alu", START_DELTAHDL)
    assert run_main(["e2e", "test/src/e2e"], lines) == 0


def test_an_e2e_suite_starting_no_deltahdl_answers_one(run_main: Runner) -> None:
    assert run_main(["e2e", "test/src/e2e"], case_lines("alu")) == 1


def test_a_finding_is_annotated_on_the_test_source(
    run_main: Runner, capsys: pytest.CaptureFixture[str],
) -> None:
    run_main(["integration", "t.cpp"], case_lines("S.A"))
    assert "::error file=t.cpp::S.A uses nothing outside its process" in (
        capsys.readouterr().out
    )


def test_a_case_run_without_a_marker_is_annotated(
    run_main: Runner, capsys: pytest.CaptureFixture[str],
) -> None:
    run_main(["unit", "t.cpp"], [ran("S.B")])
    assert "::error file=t.cpp::S.B ran without a case marker" in (
        capsys.readouterr().out
    )


def test_a_case_pytest_ran_unmarked_is_annotated_on_the_tests(
    run_main: Runner, capsys: pytest.CaptureFixture[str],
) -> None:
    report = '<testsuites><testcase name="a"/><testcase name="b"/></testsuites>'
    with patch.object(
        assert_tests_are_in_their_tier, "read_report", return_value=report,
    ):
        run_main(["unit", "tests/unit", "junit.xml"], case_lines("a"))
    assert (
        "::error file=tests/unit::pytest ran 2 cases, but the trace marks 1"
        in capsys.readouterr().out
    )


def test_the_summary_counts_cases_calls_and_findings(
    run_main: Runner, capsys: pytest.CaptureFixture[str],
) -> None:
    run_main(["integration", "t.cpp"], case_lines("S.A", OPEN_A_FILE))
    assert capsys.readouterr().out == (
        "t.cpp: 1 cases traced, 1 calls outside the process, 0 findings\n"
    )


def test_running_the_package_exits_with_the_status_main_returned(
    exit_code_of_the_package: Callable[[Callable[[], object]], int | str | None],
) -> None:
    assert exit_code_of_the_package(lambda: 2) == 2
