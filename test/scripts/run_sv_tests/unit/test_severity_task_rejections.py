from types import ModuleType
from typing import Any
from unittest.mock import MagicMock, patch

_TEST = "/suite/chapter-16/16.15--property-disable-iff-fail.sv"
_UNNUMBERED_TEST = "/suite/chapter-16/property-disable-iff-fail.sv"
_SIMULATED = {
    "should_fail_because": "disable iff uses wrong reset polarity",
    "type": "simulation",
    "tags": "16.15",
}


def _evaluate(
    rst: ModuleType, stderr: str, metadata: dict[str, str], path: str = _TEST,
) -> tuple[str, int]:
    run = MagicMock(returncode=1, stdout="", stderr=stderr)
    with patch.object(rst, "parse_metadata", return_value=metadata), \
         patch.object(rst.subprocess, "run", return_value=run):
        result: dict[str, Any]
        result, ok = rst.build_result(path)
    return result["status"], ok


def test_a_simulation_failed_by_the_tests_own_fatal_evaluates_as_a_pass(
    rst: ModuleType,
) -> None:
    stderr = f"[50] FATAL top ({_TEST}:55): property check failed\n"
    assert _evaluate(rst, stderr, _SIMULATED) == ("pass", 1)


def test_a_simulation_failed_by_the_tests_own_error_evaluates_as_a_pass(
    rst: ModuleType,
) -> None:
    stderr = f"[450] ERROR top.dut ({_TEST}:12): Assertion failed.\n"
    assert _evaluate(rst, stderr, _SIMULATED) == ("pass", 1)


def test_a_simulation_failed_by_a_fatal_in_another_file_does_not_evaluate_as_a_pass(
    rst: ModuleType,
) -> None:
    stderr = "[0] FATAL top (/suite/third_party/uvm/uvm_pkg.sv:9): no factory\n"
    assert _evaluate(rst, stderr, _SIMULATED) == ("fail", 0)


def test_a_fatal_naming_the_test_outside_a_simulation_does_not_evaluate_as_a_pass(
    rst: ModuleType,
) -> None:
    stderr = f"[50] FATAL top ({_TEST}:55): property check failed\n"
    elaborated = {**_SIMULATED, "type": "elaboration"}
    assert _evaluate(rst, stderr, elaborated) == ("fail", 0)


def test_a_simulation_naming_no_clause_failed_by_its_own_fatal_does_not_evaluate_as_a_pass(
    rst: ModuleType,
) -> None:
    stderr = f"[50] FATAL top ({_UNNUMBERED_TEST}:55): property check failed\n"
    untagged = {**_SIMULATED, "tags": "assertions"}
    assert _evaluate(rst, stderr, untagged, _UNNUMBERED_TEST) == ("fail", 0)
