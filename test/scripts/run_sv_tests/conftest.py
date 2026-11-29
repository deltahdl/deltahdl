from collections.abc import Callable
from pathlib import Path
from types import ModuleType
from typing import Any
from unittest.mock import MagicMock, patch

import pytest

_PKG = Path(__file__).resolve().parents[3] / "scripts" / "run_sv_tests"


@pytest.fixture()
def rst(module_loader: Callable[[str, Path], ModuleType]) -> ModuleType:
    return module_loader("run_sv_tests", _PKG / "__init__.py")


@pytest.fixture()
def capture_run_cmd() -> Callable[[ModuleType, Callable[[], Any]], list[str]]:
    def capture(module: ModuleType, call: Callable[[], Any]) -> list[str]:
        mock_result = MagicMock(returncode=0, stderr="")
        with patch.object(
            module.subprocess, "run", return_value=mock_result,
        ) as mock_run:
            call()
        cmd: list[str] = mock_run.call_args[0][0]
        return cmd

    return capture


@pytest.fixture()
def run_main_over_one_passing_file() -> Callable[[ModuleType, list[str]], None]:
    def run(module: ModuleType, options: list[str]) -> None:
        with patch("sys.argv", ["run_sv_tests.py", *options]), \
             patch.object(module, "check_binary"), \
             patch.object(module.glob, "glob", return_value=["/tests/chapter-5/a.sv"]), \
             patch.object(
                 module.subprocess, "run",
                 return_value=MagicMock(returncode=0, stderr=""),
             ), \
             patch.object(module, "load_libraries", return_value={}), \
             patch.object(module, "parse_metadata", return_value={}):
            module.main()

    return run


@pytest.fixture()
def sv_test_tree(tmp_path: Path) -> Path:
    ch5 = tmp_path / "chapter-5"
    ch5.mkdir()
    (ch5 / "alpha.sv").write_text("module alpha; endmodule\n")
    (ch5 / "beta.sv").write_text("module beta; endmodule\n")

    ch6 = tmp_path / "chapter-6"
    ch6.mkdir()
    (ch6 / "gamma.sv").write_text("module gamma; endmodule\n")

    return tmp_path
