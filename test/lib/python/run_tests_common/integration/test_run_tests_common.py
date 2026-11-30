import subprocess
import sys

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
