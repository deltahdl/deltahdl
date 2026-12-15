import sys
from collections.abc import Callable
from unittest.mock import patch

import pytest

import assert_python_coverage_of_each_tier as package


def _status_over(
    monkeypatch: pytest.MonkeyPatch, missing_lines: list[int],
) -> int:
    monkeypatch.setattr(sys, "argv", ["prog", "pkg", "test/pkg", "reports"])
    report = {"files": {"pkg/m.py": {
        "missing_lines": missing_lines, "missing_branches": [],
    }}}
    with (
        patch.object(package, "read_sources", return_value={
            "pkg/m.py": "def decides():\n    return 1\n",
        }),
        patch.object(package, "read_tests", return_value=["test/pkg/unit/test_m.py"]),
        patch.object(package, "read_reports", return_value={"unit": report}),
    ):
        return package.main()


def test_a_package_each_tier_covers_answers_zero(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    assert _status_over(monkeypatch, []) == 0


def test_a_package_with_a_gap_answers_one(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    assert _status_over(monkeypatch, [2]) == 1


def test_each_finding_is_printed(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    _status_over(monkeypatch, [2])
    assert "line 2 of decides is reached by no unit test\n" in (
        capsys.readouterr().out
    )


def test_a_missing_argument_answers_two(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "argv", ["prog", "pkg", "test/pkg"])
    assert package.main() == 2


def test_running_the_package_exits_with_the_status_main_returned(
    exit_code_of_the_package: Callable[[Callable[[], object]], int | str | None],
) -> None:
    assert exit_code_of_the_package(lambda: 2) == 2
