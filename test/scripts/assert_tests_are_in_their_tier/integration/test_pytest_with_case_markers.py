import runpy
import sys
from pathlib import Path
from unittest.mock import call, patch

import pytest

from assert_tests_are_in_their_tier import pytest_with_case_markers

TESTS = """def test_passes():
    assert True


def test_fails():
    assert False
"""


def _run(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, test: str,
) -> tuple[int | str | None, list[object]]:
    (tmp_path / "test_two.py").write_text(TESTS)
    monkeypatch.setattr(sys, "argv", [
        "prog", f"--rootdir={tmp_path}", "--import-mode=importlib",
        "-p", "no:cacheprovider", f"{tmp_path / 'test_two.py'}::{test}",
    ])
    with (
        patch.object(pytest_with_case_markers, "write_case_marker") as write,
        pytest.raises(SystemExit) as raised,
    ):
        runpy.run_module(pytest_with_case_markers.__name__, run_name="__main__")
    return raised.value.code, list(write.call_args_list)


def test_a_case_pytest_runs_is_marked_under_its_node_id(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    assert _run(monkeypatch, tmp_path, "test_passes")[1] == [
        call("start", "test_two.py::test_passes"),
        call("end", "test_two.py::test_passes"),
    ]


@pytest.mark.parametrize(("test", "status"), [("test_passes", 0), ("test_fails", 1)])
def test_the_run_exits_with_the_status_of_pytest(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, test: str, status: int,
) -> None:
    assert _run(monkeypatch, tmp_path, test)[0] == status
