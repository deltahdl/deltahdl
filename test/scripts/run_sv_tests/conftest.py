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
