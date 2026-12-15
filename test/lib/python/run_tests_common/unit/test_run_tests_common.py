from pathlib import Path
from types import ModuleType
from unittest.mock import MagicMock, patch

import pytest

from lib.python import run_tests_common


def test_binary_equals_expected_path() -> None:
    expected = run_tests_common.REPO_ROOT / "build" / "src" / "deltahdl"
    assert run_tests_common.BINARY == expected


def test_no_color_env_disables_colors(reload_no_color: ModuleType) -> None:
    mod = reload_no_color
    assert (mod.GREEN, mod.RED, mod.RESET) == ("", "", "")


def test_ci_env_enables_colors_on_tty(reload_with_colors: ModuleType) -> None:
    mod = reload_with_colors
    assert (mod.GREEN, mod.RED, mod.RESET) == (
        "\033[32m",
        "\033[31m",
        "\033[0m",
    )


def test_a_case_marker_is_written_to_no_descriptor() -> None:
    with patch("os.write") as write:
        run_tests_common.write_case_marker("start", "alu")
    assert write.call_args.args == (-1, b"deltahdl-case-start alu\n")


def test_a_case_marker_nothing_receives_raises_nothing(
    capsys: pytest.CaptureFixture[str],
) -> None:
    run_tests_common.write_case_marker("end", "alu")
    assert capsys.readouterr() == ("", "")


def test_exits_when_binary_missing() -> None:
    mock_binary = MagicMock(spec=Path)
    mock_binary.exists.return_value = False
    exit_code: int | str | None = None
    try:
        with patch("lib.python.run_tests_common.BINARY", mock_binary):
            run_tests_common.check_binary()
    except SystemExit as exc:
        exit_code = exc.code
    assert exit_code == 1


def test_returns_normally_when_binary_exists() -> None:
    mock_binary = MagicMock(spec=Path)
    mock_binary.exists.return_value = True
    with patch("lib.python.run_tests_common.BINARY", mock_binary):
        run_tests_common.check_binary()
        assert mock_binary.exists.called


def test_pass_output_contains_pass_and_name(capsys: pytest.CaptureFixture[str]) -> None:
    run_tests_common.print_result(True, "my_test")
    out = capsys.readouterr().out
    assert all(s in out for s in ("PASS", "my_test"))


def test_fail_output_contains_fail_and_name(capsys: pytest.CaptureFixture[str]) -> None:
    run_tests_common.print_result(False, "my_test")
    out = capsys.readouterr().out
    assert all(s in out for s in ("FAIL", "my_test"))


def test_startup_then_print(capsys: pytest.CaptureFixture[str]) -> None:
    mock_binary = MagicMock(spec=Path)
    mock_binary.exists.return_value = True
    with patch("lib.python.run_tests_common.BINARY", mock_binary):
        run_tests_common.check_binary()
    run_tests_common.print_result(True, "startup_check")
    out = capsys.readouterr().out
    assert all(s in out for s in ("PASS", "startup_check"))


def test_colors_all_empty_when_no_color(reload_no_color: ModuleType) -> None:
    mod = reload_no_color
    assert all(v == "" for v in (mod.GREEN, mod.RED, mod.RESET))


def test_colors_all_nonempty_when_tty(reload_with_colors: ModuleType) -> None:
    mod = reload_with_colors
    assert all(v != "" for v in (mod.GREEN, mod.RED, mod.RESET))


def test_binary_is_under_repo_root() -> None:
    assert str(run_tests_common.BINARY).startswith(str(run_tests_common.REPO_ROOT))


def test_public_names_are_accessible() -> None:
    expected = [
        "REPO_ROOT",
        "BINARY",
        "GREEN",
        "RED",
        "RESET",
        "check_binary",
        "print_result",
    ]
    assert all(hasattr(run_tests_common, n) for n in expected)
