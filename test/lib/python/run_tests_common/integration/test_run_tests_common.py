import subprocess
import sys
from contextlib import suppress
from pathlib import Path
from unittest.mock import patch

import pytest

from lib.python import run_tests_common

REPO_ROOT = run_tests_common.REPO_ROOT


def test_import_succeeds_in_subprocess() -> None:
    repo_root = str(REPO_ROOT)
    result = subprocess.run(
        [
            sys.executable,
            "-c",
            f"import sys; sys.path.insert(0, {repo_root!r}); "
            "from lib.python import run_tests_common",
        ],
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert result.returncode == 0, f"Import failed: {result.stderr}"


def test_repo_root_contains_scripts_dir() -> None:
    scripts_dir = run_tests_common.REPO_ROOT / "scripts"
    assert scripts_dir.is_dir(), (
        f"Expected scripts/ directory at {scripts_dir}"
    )


def test_a_binary_on_disk_ends_nothing_and_prints_nothing(
    tmp_path: Path, capsys: pytest.CaptureFixture[str],
) -> None:
    binary = tmp_path / "deltahdl"
    binary.write_text("")
    with patch.object(run_tests_common, "BINARY", binary):
        run_tests_common.check_binary()
    assert capsys.readouterr().err == ""


def test_a_binary_not_on_disk_ends_the_run(tmp_path: Path) -> None:
    with patch.object(run_tests_common, "BINARY", tmp_path / "deltahdl"), \
         pytest.raises(SystemExit, match="^1$"):
        run_tests_common.check_binary()


def test_a_binary_not_on_disk_is_named(
    tmp_path: Path, capsys: pytest.CaptureFixture[str],
) -> None:
    absent = tmp_path / "deltahdl"
    with patch.object(run_tests_common, "BINARY", absent), suppress(SystemExit):
        run_tests_common.check_binary()
    assert capsys.readouterr().err == f"error: binary not found at {absent}\n"


def test_reads_the_text_of_a_source_as_utf_8(tmp_path: Path) -> None:
    source = tmp_path / "test.sv"
    source.write_bytes("// §5.10\n".encode())
    assert run_tests_common.source_text(str(source)) == "// §5.10\n"


def test_runs_a_real_process(capsys: pytest.CaptureFixture[str]) -> None:
    run_tests_common.run_reported(
        [sys.executable, "-c", "import sys; print('hi'); sys.exit(4)"],
        timeout=30,
    )
    assert "    exit status 4\n    stdout:\n      hi\n" in capsys.readouterr().out


SLEEP = [sys.executable, "-c", "import time; time.sleep(60)"]


def test_stops_a_real_process_at_its_time_limit() -> None:
    with pytest.raises(subprocess.TimeoutExpired):
        run_tests_common.run_reported(SLEEP, timeout=0.2)


def test_says_after_how_long_a_real_process_was_stopped(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with suppress(subprocess.TimeoutExpired):
        run_tests_common.run_reported(SLEEP, timeout=0.2)
    assert "    timed out after 0.2 s\n" in capsys.readouterr().out
