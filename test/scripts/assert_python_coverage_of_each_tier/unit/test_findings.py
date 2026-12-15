from typing import Any

import pytest

from assert_python_coverage_of_each_tier import findings

SOURCE = """def decides(flag):
    if flag:
        return 1
    return 2


def reads(path):
    return path.read_text()
"""
SOURCES = {"pkg/m.py": SOURCE}
TESTS = ["test/pkg/unit/test_m.py", "test/pkg/integration/test_m.py"]


def _report(
    lines: list[int] | None = None, branches: list[list[int]] | None = None,
    path: str = "pkg/m.py",
) -> dict[str, Any]:
    return {"files": {path: {
        "missing_lines": lines or [], "missing_branches": branches or [],
    }}}


def test_functions_each_reached_by_their_own_tier_leave_no_finding() -> None:
    assert not findings(SOURCES, TESTS, {
        "unit": _report([8]), "integration": _report([2, 3, 4], [[2, 3], [2, 4]]),
    })


def test_a_line_only_the_other_tier_reaches_is_reported() -> None:
    assert findings(SOURCES, TESTS, {
        "unit": _report([3, 8]), "integration": _report(),
    }) == [
        "::error file=pkg/m.py,line=3::line 3 of decides is reached by no unit"
        " test",
    ]


def test_a_line_that_reads_a_file_is_for_the_integration_tests() -> None:
    assert findings(SOURCES, TESTS, {
        "unit": _report(), "integration": _report([8]),
    }) == [
        "::error file=pkg/m.py,line=8::line 8 of reads is reached by no"
        " integration test",
    ]


def test_a_branch_no_test_of_the_tier_takes_is_reported() -> None:
    assert findings(SOURCES, TESTS, {
        "unit": _report([], [[2, 4]]), "integration": _report(),
    }) == [
        "::error file=pkg/m.py,line=2::the branch from line 2 of decides to"
        " line 4 is taken by no unit test",
    ]


def test_a_branch_out_of_the_function_is_reported_as_its_exit() -> None:
    assert findings(SOURCES, TESTS, {
        "unit": _report([], [[2, -1]]), "integration": _report(),
    }) == [
        "::error file=pkg/m.py,line=2::the branch from line 2 of decides to"
        " its exit is taken by no unit test",
    ]


def test_a_tier_with_no_report_fails_for_each_function_it_should_reach() -> None:
    assert findings(SOURCES, TESTS[:1], {"unit": _report()}) == [
        "::error file=pkg/m.py,line=8::reads calls .read_text, so it is for the"
        " integration tests to reach, but the module has no integration test",
    ]


def test_a_unit_tier_with_no_report_names_what_it_should_reach() -> None:
    assert findings(SOURCES, TESTS[1:], {"integration": _report()}) == [
        "::error file=pkg/m.py,line=2::decides calls nothing outside the"
        " process, so it is for the unit tests to reach, but the module has no"
        " unit test",
    ]


def test_a_tier_with_no_function_to_reach_needs_no_report() -> None:
    assert not findings(
        {"pkg/m.py": "def decides():\n    return 1\n"}, TESTS[:1],
        {"unit": _report()},
    )


def test_a_report_that_leaves_out_the_file_is_reported() -> None:
    reports = {"unit": _report(path="pkg/other.py"), "integration": _report()}
    assert findings(SOURCES, TESTS, reports) == [
        "::error file=pkg/m.py,line=2::the unit report leaves out the file, so"
        " no unit test is shown to reach decides",
    ]


def test_import_time_code_either_tier_reaches_is_not_reported() -> None:
    assert not findings({"pkg/m.py": "LIMIT = 3\n"}, TESTS, {
        "unit": _report([1]), "integration": _report(),
    })


def test_import_time_code_no_tier_reaches_is_reported() -> None:
    assert findings({"pkg/m.py": "LIMIT = 3\n"}, TESTS, {
        "unit": _report([1]), "integration": _report([1]),
    }) == [
        "::error file=pkg/m.py,line=1::line 1 of <module> is reached by no unit"
        " or integration test",
    ]


def test_a_test_file_in_neither_tiers_directory_is_reported() -> None:
    assert findings(
        {"pkg/m.py": "LIMIT = 3\n"}, ["test/pkg/test_loose.py"],
        {"unit": _report()},
    ) == [
        "::error file=test/pkg/test_loose.py::test/pkg/test_loose.py is in"
        " neither the unit nor the integration directory, so no tier runs it",
    ]


def test_a_package_with_no_code_is_reported() -> None:
    assert findings({}, [], {}) == ["::error::the package holds no code"]


def test_the_size_and_the_findings_of_each_tier_are_printed(
    capsys: pytest.CaptureFixture[str],
) -> None:
    findings(SOURCES, TESTS, {"unit": _report([3]), "integration": _report()})
    assert capsys.readouterr().out == (
        "unit tier: 1 of 3 bodies, 1 findings\n"
        "integration tier: 1 of 3 bodies, 0 findings\n"
        "unit or integration tier: 1 of 3 bodies, 0 findings\n"
    )
