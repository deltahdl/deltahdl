from collections.abc import Callable
from types import ModuleType
from unittest.mock import MagicMock, patch

import pytest

SourceFile = Callable[[str, str], str]


@pytest.mark.parametrize("line", [
    '\t$display(":assert: (%d == 5)", add(5));',
    '\t$write(":assert: (%d == 1)\\n", a);',
    '\t$displayh(":assert: (\'%h\' == \'ff\')", a);',
    '\t$display(":assert:(True)");',
    '\t$display(":assert: (False == %d)", a);',
])
def test_a_displayed_assertion_must_be_printed(rst: ModuleType, line: str) -> None:
    assert rst.required_assertions(line) == 1


def test_each_displayed_assertion_must_be_printed(rst: ModuleType) -> None:
    source = (
        '\t$display(":assert: (%d == 7)", $countones(val));\n'
        "\tval = 0;\n"
        '\t$display(":assert: (%d == 0)", $countones(val));\n'
    )
    assert rst.required_assertions(source) == 2


@pytest.mark.parametrize("line", [
    "\t// Not an :assert: as fails tests on all simulators tried",
    '\t// $display(":assert: (%d == 1)", a);',
    '\tassert property (p) else $fatal(1, $sformatf("check failed :assert: (True)"));',
    '\t`uvm_info(label, $sformatf("seq failed :assert: (False)"), UVM_LOW);',
    '\t$display(":assert: (False)");',
    '\t$display(":assert:(False)");',
    '\t$display("no assertion here");',
])
def test_a_line_no_correct_run_prints_need_not_be_printed(
    rst: ModuleType, line: str,
) -> None:
    assert rst.required_assertions(line) == 0


def _simulate(
    rst: ModuleType, source_file: SourceFile, stdout: str,
) -> tuple[bool, str, int]:
    source = source_file(
        "/suite/test.sv",
        "module top;\n"
        "initial begin\n"
        '\t$display(":assert: (%d == 1)", 1);\n'
        '\t$display(":assert: (%d == 2)", 2);\n'
        "end\n"
        "endmodule\n",
    )
    mock_result = MagicMock(returncode=0, stdout=stdout, stderr="")
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        outcome: tuple[bool, str, int] = rst.run_test(source, mode="simulation")
    return outcome


def test_a_simulation_printing_none_of_its_assertions_fails(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    assert _simulate(rst, source_file, "")[0] is False


def test_a_simulation_printing_fewer_assertions_than_its_source_must_print_fails(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    assert _simulate(rst, source_file, ":assert: (1 == 1)\n") == (
        False,
        "The run printed 1 :assert: line(s), but its source must print at least 2",
        0,
    )


def test_a_simulation_printing_every_assertion_of_its_source_passes(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    assert _simulate(rst, source_file, ":assert: (1 == 1)\n:assert: (2 == 2)\n") == (
        True, "", 0,
    )
