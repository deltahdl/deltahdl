import subprocess
from collections.abc import Callable
from pathlib import Path
from types import ModuleType
from typing import Any
from unittest.mock import MagicMock, patch

import pytest

SourceFile = Callable[[str, str], str]
CaptureRunCmd = Callable[[ModuleType, Callable[[], Any]], list[str]]


def _d_flag_values(cmd: list[str]) -> list[str]:
    return [
        cmd[i + 1] for i, v in enumerate(cmd) if v == "-D" and i + 1 < len(cmd)
    ]


def _simulate_over_a_failing_assertion(
    rst: ModuleType, source_file: SourceFile,
) -> tuple[bool, str, int]:
    source = source_file(
        "/suite/test.sv",
        'module top; initial $display(":assert: (%d == 2)", 1); endmodule\n')
    mock_result = MagicMock(
        returncode=0, stdout=":assert: (1 == 2)\n", stderr=""
    )
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        outcome: tuple[bool, str, int] = rst.run_test(
            source, mode="simulation",
        )
    return outcome


def test_returns_naturally_sorted_paths(rst: ModuleType) -> None:
    fake_paths = [
        "/x/chapter-25/3-interface.sv",
        "/x/chapter-5/10-arrays.sv",
        "/x/chapter-5/3-types.sv",
        "/x/chapter-26/1-pkg.sv",
    ]
    with patch.object(rst.glob, "glob", return_value=fake_paths):
        result = rst.collect_tests()
    assert result == [
        "/x/chapter-5/3-types.sv",
        "/x/chapter-5/10-arrays.sv",
        "/x/chapter-25/3-interface.sv",
        "/x/chapter-26/1-pkg.sv",
    ]


def test_returns_empty_when_no_files(rst: ModuleType) -> None:
    with patch.object(rst.glob, "glob", return_value=[]):
        result = rst.collect_tests()
    assert result == []


def test_returns_true_on_exit_zero(rst: ModuleType) -> None:
    mock_result = MagicMock(returncode=0, stderr="",
    )
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        actual = rst.run_test("/fake/test.sv")
    assert actual == (True, "", 0)


def test_returns_false_on_nonzero_exit(rst: ModuleType) -> None:
    mock_result = MagicMock(returncode=1, stderr="parse error\n")
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        actual = rst.run_test("/fake/test.sv")
    assert actual == (False, "parse error\n", 1)


def test_reports_the_code_a_signal_death_leaves(rst: ModuleType) -> None:
    mock_result = MagicMock(returncode=-11, stderr="")
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        actual = rst.run_test("/fake/test.sv")
    assert actual == (False, "", -11)


def test_timeout_propagates(rst: ModuleType) -> None:
    raised = False
    with patch.object(
        rst.subprocess, "run",
        side_effect=subprocess.TimeoutExpired(cmd="x", timeout=30),
    ):
        try:
            rst.run_test("/fake/test.sv")
        except subprocess.TimeoutExpired:
            raised = True
    assert raised


def test_simulate_pass_with_assertions(rst: ModuleType, source_file: SourceFile) -> None:
    source = source_file(
        "/suite/test.sv",
        'module top; initial $display(":assert: (True)"); endmodule\n')
    mock_result = MagicMock(returncode=0, stdout=":assert: (True)\n", stderr="",
    )
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        actual = rst.run_test(source, mode="simulation")
    assert actual == (True, "", 0)


def test_simulate_fail_on_assertion(rst: ModuleType, source_file: SourceFile) -> None:
    ok, _, _ = _simulate_over_a_failing_assertion(rst, source_file)
    assert ok is False


def test_simulate_names_the_failed_assertion(rst: ModuleType, source_file: SourceFile) -> None:
    _, detail, _ = _simulate_over_a_failing_assertion(rst, source_file)
    assert "Assertion failed" in detail


def test_simulate_fail_on_nonzero_exit(rst: ModuleType) -> None:
    mock_result = MagicMock(returncode=1, stdout="", stderr="error\n")
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        actual = rst.run_test("/fake/test.sv", mode="simulation")
    assert actual == (False, "error\n", 1)


def test_defines_passed_as_dash_d_flags(rst: ModuleType, capture_run_cmd: CaptureRunCmd) -> None:
    cmd = capture_run_cmd(
        rst, lambda: rst.run_test("/fake/test.sv", defines=["FOO", "BAR=2"]),
    )
    assert _d_flag_values(cmd) == ["FOO", "BAR=2"]


def test_library_incdirs_and_files_precede_the_file(
    rst: ModuleType, capture_run_cmd: CaptureRunCmd,
) -> None:
    library = rst.Library(("/lib/uvm_pkg.sv",), ("/lib/src",), ())
    cmd = capture_run_cmd(
        rst, lambda: rst.run_test("/fake/test.sv", library=library),
    )
    assert cmd[-3:] == ["+incdir+/lib/src", "/lib/uvm_pkg.sv", "/fake/test.sv"]


def test_library_defines_precede_the_files_own(
    rst: ModuleType, capture_run_cmd: CaptureRunCmd,
) -> None:
    library = rst.Library(("/lib/uvm_pkg.sv",), ("/lib/src",), ("UVM_NO_DPI",))
    cmd = capture_run_cmd(
        rst,
        lambda: rst.run_test("/fake/test.sv", defines=["FOO"], library=library),
    )
    assert _d_flag_values(cmd) == ["UVM_NO_DPI", "FOO"]


def test_no_library_adds_nothing_before_the_file(
    rst: ModuleType, capture_run_cmd: CaptureRunCmd,
) -> None:
    cmd = capture_run_cmd(rst, lambda: rst.run_test("/fake/test.sv"))
    assert cmd[-2:] == ["--lint-only", "/fake/test.sv"]


@pytest.mark.parametrize(
    ("type_line", "mode"),
    [
        ("preprocessing", "preprocessing"),
        ("preprocessing parsing", "parsing"),
        ("parsing", "parsing"),
        ("elaboration", "elaboration"),
        ("parsing elaboration", "elaboration"),
        ("simulation elaboration parsing", "simulation"),
        ("simulation_without_run elaboration", "simulation_without_run"),
    ],
)
def test_run_mode_is_the_first_of_the_suites_modes_the_type_lists(
    rst: ModuleType, type_line: str, mode: str,
) -> None:
    assert rst.run_mode({"type": type_line}) == mode


def test_run_mode_of_a_file_without_a_type_is_elaboration(rst: ModuleType) -> None:
    assert rst.run_mode({"tags": "5.10"}) == "elaboration"


def test_run_mode_raises_on_a_type_naming_no_mode(rst: ModuleType) -> None:
    with pytest.raises(ValueError, match="no run mode among"):
        rst.run_mode({"type": "linting"})


@pytest.mark.parametrize(
    ("mode", "option"),
    [
        ("parsing", "--parse-only"),
        ("preprocessing", "--parse-only"),
        ("elaboration", "--lint-only"),
        ("simulation_without_run", "--lint-only"),
    ],
)
def test_run_test_passes_the_option_that_stops_at_its_mode(
    rst: ModuleType, capture_run_cmd: CaptureRunCmd, mode: str, option: str,
) -> None:
    cmd = capture_run_cmd(rst, lambda: rst.run_test("/fake/test.sv", mode=mode))
    assert cmd[1:] == [option, "/fake/test.sv"]


def test_run_test_in_simulation_mode_passes_no_stage_option(
    rst: ModuleType, capture_run_cmd: CaptureRunCmd, source_file: SourceFile,
) -> None:
    source = source_file(
        "/suite/test.sv",
        "module top; endmodule\n",
    )
    cmd = capture_run_cmd(
        rst, lambda: rst.run_test(source, mode="simulation"),
    )
    assert cmd[1:] == [source]


def test_run_test_in_a_parsing_mode_judges_by_the_exit_status_alone(
    rst: ModuleType,
) -> None:
    mock_result = MagicMock(returncode=0, stdout=":assert: (1 == 2)\n", stderr="")
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        actual = rst.run_test("/fake/test.sv", mode="preprocessing")
    assert actual == (True, "", 0)


def test_a_file_typed_preprocessing_is_run_to_the_parser_alone(
    rst: ModuleType, source_file: SourceFile, capture_run_cmd: CaptureRunCmd,
) -> None:
    sv = source_file(
        "/suite/chapter-22/expansion.sv",
        "/*\n:name: expansion\n:type: preprocessing\n:tags: 22.5.1\n*/\n"
        "`define append(f) f``_master\nmodule top();\n"
        "initial $display(`append(clock));\nendmodule\n"
    )
    cmd = capture_run_cmd(rst, lambda: rst.build_result(sv))
    assert cmd[-2:] == ["--parse-only", sv]


def test_a_file_whose_type_names_no_mode_evaluates_as_a_fail(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    sv = source_file(
        "/suite/chapter-5/linting.sv",
        "/*\n:name: linting\n:type: linting\n*/\nmodule m; endmodule\n",
    )
    result, ok = rst.build_result(sv)
    assert (ok, result["status"], result["stderr"]) == (
        0, "fail", "ValueError: no run mode among ['linting']",
    )


_LIBRARIES = {
    "uvm": ("/tp/tests/uvm/src/uvm_pkg.sv", "/tp/tests/uvm/src"),
    "uvm-1.2": ("/tp/tests/uvm-1.2/src/uvm_pkg.sv", "/tp/tests/uvm-1.2/src"),
}


def _libraries(rst: ModuleType) -> dict[str, Any]:
    return {
        tag: rst.Library((file,), (incdir,), ("UVM_NO_DPI",))
        for tag, (file, incdir) in _LIBRARIES.items()
    }


def test_library_for_picks_the_library_the_tags_name(rst: ModuleType) -> None:
    library = rst.library_for({"tags": "uvm-random uvm"}, _libraries(rst))
    assert library == rst.Library(
        ("/tp/tests/uvm/src/uvm_pkg.sv",), ("/tp/tests/uvm/src",),
        ("UVM_NO_DPI",),
    )


def test_library_for_matches_a_tag_whole(rst: ModuleType) -> None:
    library = rst.library_for({"tags": "uvm-1.2"}, _libraries(rst))
    assert library == rst.Library(
        ("/tp/tests/uvm-1.2/src/uvm_pkg.sv",), ("/tp/tests/uvm-1.2/src",),
        ("UVM_NO_DPI",),
    )


def test_library_for_is_empty_without_a_library_tag(rst: ModuleType) -> None:
    assert rst.library_for({"tags": "18.5"}, _libraries(rst)) == rst.Library((), (), ())


def test_library_for_is_empty_without_tags(rst: ModuleType) -> None:
    assert rst.library_for({}, _libraries(rst)) == rst.Library((), (), ())


def _expected_rejection(
    source_file: SourceFile, tags: str, file_name: str,
) -> str:
    tag_line = f":tags: {tags}\n" if tags else ""
    return source_file(
        f"/suite/chapter-5/{file_name}",
        f"/*\n:name: xfail\n{tag_line}"
        ":should_fail_because: bad code\n*/\nmodule m; endmodule\n"
    )


def _evaluate_rejection_of_file(
    rst: ModuleType, sv: str, returncode: int, stderr: str,
) -> tuple[dict[str, Any], int]:
    mock_result = MagicMock(returncode=returncode, stderr=stderr)
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        evaluated: tuple[dict[str, Any], int] = rst.build_result(sv)
        return evaluated


def _evaluate_expected_rejection(
    rst: ModuleType, source_file: SourceFile, returncode: int, stderr: str,
    tags: str = "5.10",
) -> tuple[dict[str, Any], int]:
    sv = _expected_rejection(source_file, tags, "xfail.sv")
    return _evaluate_rejection_of_file(rst, sv, returncode, stderr)


def _build_result_over_a_simulation_file(
    rst: ModuleType, source_file: SourceFile,
) -> tuple[dict[str, Any], int, list[str]]:
    sv = source_file(
        "/suite/chapter-7/sim.sv",
        "/*\n:name: sim\n:type: simulation elaboration parsing\n"
        ":tags: 7.3.2\n*/\nmodule m; endmodule\n"
    )
    mock_result = MagicMock(
        returncode=0, stdout=":assert: (True)\n", stderr=""
    )
    with patch.object(
        rst.subprocess, "run", return_value=mock_result,
    ) as mock_run:
        result, ok = rst.build_result(sv)
    cmd: list[str] = mock_run.call_args[0][0]
    return result, ok, cmd


class TestBuildResult:
    def test_pass_returns_correct_dict(self, rst: ModuleType, source_file: SourceFile) -> None:
        sv = source_file(
            "/suite/chapter-5/foo.sv",
            "/*\n:name: foo\n:tags: 5.10\n*/\nmodule m; endmodule\n",
    )
        mock_result = MagicMock(returncode=0, stderr="")
        with patch.object(rst.subprocess, "run", return_value=mock_result):
            result, ok = rst.build_result(sv)
        verdict = (ok, result["name"], result["chapter"], result["status"])
        assert verdict == (1, "5.10--foo.sv", "chapter-5", "pass")

    def test_fail_returns_correct_dict(self, rst: ModuleType, source_file: SourceFile) -> None:
        sv = source_file(
            "/suite/chapter-5/bar.sv",
            "/*\n:name: bar\n:tags: 5.10\n*/\nmodule m; endmodule\n",
        )
        mock_result = MagicMock(returncode=1, stderr="error\n")
        with patch.object(rst.subprocess, "run", return_value=mock_result):
            result, ok = rst.build_result(sv)
        assert (ok, result["status"]) == (0, "fail")

    def test_timeout_returns_timeout_status(self, rst: ModuleType, source_file: SourceFile) -> None:
        sv = source_file(
            "/suite/chapter-5/slow.sv",
            "/*\n:name: slow\n:tags: 5.10\n*/\nmodule m; endmodule\n",
        )
        with patch.object(
            rst.subprocess, "run",
            side_effect=subprocess.TimeoutExpired(cmd="x", timeout=30),
        ):
            result, ok = rst.build_result(sv)
        assert (ok, result["status"]) == (0, "timeout")

    def test_signal_death_does_not_evaluate_as_a_pass_for_an_expected_rejection(
        self, rst: ModuleType, source_file: SourceFile,
    ) -> None:
        result, ok = _evaluate_expected_rejection(rst, source_file, -11, "")
        assert (ok, result["status"]) == (0, "fail")

    def test_exit_one_with_no_diagnostic_does_not_evaluate_as_a_pass(
        self, rst: ModuleType, source_file: SourceFile,
    ) -> None:
        result, ok = _evaluate_expected_rejection(rst, source_file, 1, "")
        assert (ok, result["status"]) == (0, "fail")

    def test_acceptance_does_not_evaluate_as_a_pass_for_an_expected_rejection(
        self, rst: ModuleType, source_file: SourceFile,
    ) -> None:
        result, ok = _evaluate_expected_rejection(rst, source_file, 0, "")
        assert (ok, result["status"]) == (0, "fail")

    def test_expected_rejection_carries_should_fail_into_the_result(
        self, rst: ModuleType, source_file: SourceFile,
    ) -> None:
        sv = source_file(
            "/suite/chapter-6/redeclare.sv",
            "/*\n:name: redeclare\n:tags: 6.5\n"
            ":should_fail_because: Variable redeclaration\n*/\n"
            "module top; reg v; wire v; endmodule\n"
        )
        mock_result = MagicMock(returncode=1, stderr="redeclaration of 'v'\n",
        )
        with patch.object(rst.subprocess, "run", return_value=mock_result):
            result, _ = rst.build_result(sv)
        assert result["should_fail"] is True

    def test_defines_passed_to_command(
        self,
        rst: ModuleType,
        source_file: SourceFile,
        capture_run_cmd: CaptureRunCmd,
    ) -> None:
        sv = source_file(
            "/suite/chapter-5/defs.sv",
            "/*\n:name: defs\n:tags: 5.6.4\n"
            ":defines: TEST_VAR VAR_1=2\n*/\nmodule m; endmodule\n"
        )
        cmd = capture_run_cmd(rst, lambda: rst.build_result(sv))
        assert _d_flag_values(cmd) == ["TEST_VAR", "VAR_1=2"]

    def test_a_uvm_tagged_file_is_compiled_behind_its_library(
        self,
        rst: ModuleType,
        source_file: SourceFile,
        capture_run_cmd: CaptureRunCmd,
    ) -> None:
        sv = source_file(
            "/suite/chapter-18/uvm.sv",
            "/*\n:name: uvm\n:tags: uvm-random uvm\n*/\n"
            "`include \"uvm_macros.svh\"\nmodule m; endmodule\n"
        )
        cmd = capture_run_cmd(
            rst, lambda: rst.build_result(sv, _libraries(rst)),
        )
        assert cmd[-3:] == [
            "+incdir+/tp/tests/uvm/src", "/tp/tests/uvm/src/uvm_pkg.sv", sv,
        ]

    def test_a_file_without_a_library_tag_is_compiled_alone(
        self,
        rst: ModuleType,
        source_file: SourceFile,
        capture_run_cmd: CaptureRunCmd,
    ) -> None:
        sv = source_file(
            "/suite/chapter-18/plain.sv",
            "/*\n:name: plain\n:tags: 18.5\n*/\nmodule m; endmodule\n",
        )
        cmd = capture_run_cmd(
            rst, lambda: rst.build_result(sv, _libraries(rst)),
        )
        assert cmd[-2:] == ["--lint-only", sv]

    def test_simulation_mode_used_for_simulation_type(
        self, rst: ModuleType, source_file: SourceFile,
    ) -> None:
        cmd = _build_result_over_a_simulation_file(rst, source_file)[2]
        assert "--lint-only" not in cmd

    def test_a_simulated_file_whose_assertions_hold_evaluates_as_a_pass(
        self, rst: ModuleType, source_file: SourceFile,
    ) -> None:
        result, ok, _ = _build_result_over_a_simulation_file(rst, source_file)
        assert (ok, result["status"]) == (1, "pass")

    def test_name_includes_clause_number_from_tags(
        self, rst: ModuleType, source_file: SourceFile,
    ) -> None:
        sv = source_file(
            "/suite/chapter-7/arrays/unpacked/slice.sv",
            "/*\n:name: slice\n:tags: 7.4.3\n*/\nmodule m; endmodule\n",
        )
        mock_result = MagicMock(returncode=0, stderr="")
        with (
            patch.object(rst.subprocess, "run", return_value=mock_result),
            patch.object(rst, "TEST_DIR", Path("/suite")),
        ):
            result, _ = rst.build_result(sv)
        assert result["name"] == "7.4.3--arrays/unpacked/slice.sv"

    def test_name_skips_clause_when_already_present(
        self, rst: ModuleType, source_file: SourceFile,
    ) -> None:
        sv = source_file(
            "/suite/chapter-5/5.6.4--compiler-directives-define.sv",
            "/*\n:name: define\n:tags: 5.6.4\n*/\nmodule m; endmodule\n"
        )
        mock_result = MagicMock(returncode=0, stderr="",
        )
        with patch.object(rst.subprocess, "run", return_value=mock_result):
            result, _ = rst.build_result(sv)
        assert result["name"] == "5.6.4--compiler-directives-define.sv"

    def test_name_omits_clause_when_no_tags(self, rst: ModuleType, source_file: SourceFile) -> None:
        sv = source_file(
            "/suite/chapter-5/bare.sv",
            "/*\n:name: bare\n*/\nmodule m; endmodule\n",
        )
        mock_result = MagicMock(returncode=0, stderr="")
        with patch.object(rst.subprocess, "run", return_value=mock_result):
            result, _ = rst.build_result(sv)
        assert result["name"] == "bare.sv"

    def _build_result_with_oserror(
        self, rst: ModuleType,
    ) -> tuple[dict[str, Any], int]:
        with patch.object(
            rst, "parse_metadata",
            side_effect=OSError("read error"),
        ):
            result: tuple[dict[str, Any], int] = rst.build_result(
                "/suite/chapter-5/bad.sv",
            )
            return result

    def test_exception_returns_ok_zero(self, rst: ModuleType) -> None:
        _, ok = self._build_result_with_oserror(rst)
        assert ok == 0

    def test_exception_returns_fail_status(self, rst: ModuleType) -> None:
        result, _ = self._build_result_with_oserror(rst)
        assert result["status"] == "fail"

    def test_exception_captures_stderr(self, rst: ModuleType) -> None:
        result, _ = self._build_result_with_oserror(rst)
        assert "OSError: read error" in result["stderr"]

    def test_exception_logs_to_stderr(
        self,
        rst: ModuleType,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        self._build_result_with_oserror(rst)
        assert "read error" in capsys.readouterr().err


def test_rejection_naming_the_tagged_clause_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: enum has an x assignment (§6.19)\n",
        "6.19",
    )
    assert (ok, result["status"]) == (1, "pass")


def test_rejection_naming_a_different_clause_does_not_evaluate_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: net type mismatch (§7.3)\n",
        "6.19",
    )
    assert (ok, result["status"]) == (0, "fail")


def test_rejection_naming_no_clause_does_not_evaluate_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: cannot open include file 'x.svh'\n",
        "6.19",
    )
    assert (ok, result["status"]) == (0, "fail")


def test_rejection_for_a_file_with_no_clause_does_not_evaluate_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: net type mismatch (§7.3)\n",
        "",
    )
    assert (ok, result["status"]) == (0, "fail")


def test_rejection_naming_the_clause_the_file_name_opens_with_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_rejection_of_file(
        rst,
        _expected_rejection(
            source_file, "uvm-random", "18.6.3--behavior-of-randomization-methods_5.sv",
        ),
        1,
        "x.sv:1:1: error: randomize() is built in and cannot be overridden"
        " (§18.6.3)\n",
    )
    assert (ok, result["status"]) == (1, "pass")


def test_rejection_elsewhere_than_the_clause_the_file_name_opens_with_does_not_evaluate_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_rejection_of_file(
        rst,
        _expected_rejection(
            source_file, "uvm-random", "18.6.3--behavior-of-randomization-methods_5.sv",
        ),
        1,
        "uvm_factory.svh:1185:30: error: expected ')', got '(' (§13.5)\n",
    )
    assert (ok, result["status"]) == (0, "fail")


def test_the_clause_the_file_name_opens_with_reaches_the_result(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, _ = _evaluate_rejection_of_file(
        rst,
        _expected_rejection(
            source_file, "uvm-random", "18.8--disabling-random-variables-with-rand_mode_5.sv",
        ),
        1,
        "uvm_factory.svh:1185:30: error: expected ')', got '(' (§13.5)\n",
    )
    assert result["clause"] == "18.8"


def test_subclause_of_the_tagged_clause_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: bad randomize() call (§16.12.17)\n",
        "16.12",
    )
    assert (ok, result["status"]) == (1, "pass")


def test_rejection_under_the_2023_number_of_a_renumbered_tag_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: randc variable 'b2' is not allowed in a"
        " solve...before ordering constraint (§18.5.9)\n",
        "18.5.10",
    )
    assert (ok, result["status"]) == (1, "pass")


def _uvm_file_the_suite_expects_accepted(source_file: SourceFile) -> str:
    return source_file(
        "/suite/chapter-16/16.2--assert-uvm.sv",
        "/*\n:name: assert_test_uvm\n:tags: uvm uvm-assertions\n*/\n"
        "module m; endmodule\n"
    )


def test_a_uvm_file_rejected_under_10_9_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_rejection_of_file(
        rst,
        _uvm_file_the_suite_expects_accepted(source_file),
        1,
        "uvm_lru_cache.svh:206:10: error: an assignment pattern holds at"
        " least one expression (§10.9)\n",
    )
    assert (ok, result["status"], result["should_fail"]) == (1, "pass", True)


def test_a_uvm_file_accepted_does_not_evaluate_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_rejection_of_file(
        rst, _uvm_file_the_suite_expects_accepted(source_file), 0, "",
    )
    assert (ok, result["status"]) == (0, "fail",
    )


def test_a_uvm_file_rejected_under_its_own_tag_does_not_evaluate_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_rejection_of_file(
        rst,
        _uvm_file_the_suite_expects_accepted(source_file),
        1,
        "16.2--assert-uvm.sv:3:1: error: bad assertion (§16.2)\n",
    )
    assert (ok, result["status"], result["clause"]) == (0, "fail", "10.9")


def test_rejection_under_the_rule_a_mistagged_file_tests_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    sv = _expected_rejection(source_file, "13.4.4", "13.4.4--fork-invalid.sv")
    result, ok = _evaluate_rejection_of_file(
        rst, sv, 1,
        "13.4.4--fork-invalid.sv:21:2: error: only fork/join_none is permitted"
        " inside a function (§13.4)\n",
    )
    assert (ok, result["status"]) == (1, "pass")


@pytest.mark.parametrize("tag, name, stderr", [
    (
        "7.4.3",
        "variable-slice-zero.sv",
        "variable-slice-zero.sv:37:2: error: indexed part-select width must be"
        " a positive constant (§11.5.1)\n",
    ),
    (
        "14.3",
        "14.3--clocking-block-signals-error.sv",
        "14.3--clocking-block-signals-error.sv:28:2: error: net 'b' cannot be"
        " the target of a procedural assignment (§10.4)\n",
    ),
    (
        "11.4.14.3",
        "11.4.14.3--unpack_stream_inv.sv",
        "11.4.14.3--unpack_stream_inv.sv:25:6: error: variable 'd' declared"
        " with an initializer in a static block, task or function must be"
        " declared static or automatic (§6.21)\n",
    ),
])
def test_rejection_under_the_rule_broken_by_a_file_tagged_by_its_feature_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile, tag: str, name: str, stderr: str,
) -> None:
    sv = _expected_rejection(source_file, tag, name)
    result, ok = _evaluate_rejection_of_file(rst, sv, 1, stderr)
    assert (ok, result["status"]) == (1, "pass")


def _evaluate_the_timeformat_file(
    rst: ModuleType, source_file: SourceFile, returncode: int, stderr: str,
) -> tuple[dict[str, Any], int]:
    sv = source_file(
        "/suite/chapter-20/20.4--timeformat.sv",
        "/*\n:name: timeformat_task\n:tags: 20.4\n"
        ":type: simulation elaboration parsing\n*/\nmodule top; endmodule\n"
    )
    mock_result = MagicMock(returncode=returncode, stdout="", stderr=stderr)
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        evaluated: tuple[dict[str, Any], int] = rst.build_result(sv)
        return evaluated


def test_rejection_under_the_rule_a_file_the_suite_expects_accepted_breaks_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_the_timeformat_file(
        rst, source_file, 1,
        "20.4--timeformat.sv:23:18: error: $timeformat precision_number out of"
        " range [2 .. -15] (§20.4.3)\n",
    )
    assert (ok, result["status"]) == (1, "pass",
    )


def test_a_clean_run_of_a_file_the_suite_expects_accepted_against_a_rule_evaluates_as_a_fail(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_the_timeformat_file(rst, source_file, 0, "")
    assert (ok, result["status"]) == (0, "fail")


def test_rejection_under_another_rule_of_a_file_the_suite_expects_accepted_evaluates_as_a_fail(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_the_timeformat_file(
        rst, source_file, 1,
        "20.4--timeformat.sv:23:2: error: $printtimescale argument is not a"
        " hierarchical name (§20.4.1)\n",
    )
    assert (ok, result["status"]) == (0, "fail")


def test_a_file_the_suite_expects_accepted_against_a_rule_is_reported_as_an_expected_rejection(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, _ = _evaluate_the_timeformat_file(
        rst, source_file, 1,
        "20.4--timeformat.sv:23:18: error: $timeformat precision_number out of"
        " range [2 .. -15] (§20.4.3)\n",
    )
    assert result["should_fail"] is True


def test_rejection_under_the_rule_a_file_tagged_on_the_next_subclause_tests_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    sv = _expected_rejection(source_file, "9.3.3", "9.3.3--fork_return.sv")
    result, ok = _evaluate_rejection_of_file(
        rst, sv, 1,
        "9.3.3--fork_return.sv:22:4: error: return statement is not allowed"
        " inside a fork-join block (§9.3.2)\n",
    )
    assert (ok, result["status"]) == (1, "pass")


def test_rejection_under_the_rule_a_file_tagged_one_subclause_off_tests_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    sv = _expected_rejection(
        source_file, "18.8", "18.9--controlling-constraints-with-constraint_mode_1.sv",
    )
    result, ok = _evaluate_rejection_of_file(
        rst, sv, 1,
        "18.9--controlling-constraints-with-constraint_mode_1.sv:11:5: error:"
        " 'constraint_mode' is a built-in method and cannot be overridden"
        " (§18.9)\n",
    )
    assert (ok, result["status"]) == (1, "pass")


def test_rejection_under_the_rule_a_file_tagged_on_its_parent_test_tests_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    sv = _expected_rejection(
        source_file, "18.17.6",
        "18.17.6--aborting-productions-break-and-return_2_fail.sv",
    )
    result, ok = _evaluate_rejection_of_file(
        rst, sv, 1,
        "18.17.6--aborting-productions-break-and-return_2_fail.sv:23:20: error:"
        " randsequence production item names 'secondi', which is not one of the"
        " productions this randsequence statement declares (§18.17)\n",
    )
    assert (ok, result["status"]) == (1, "pass")


def test_rejection_under_the_name_rule_a_file_tagged_on_a_construct_tests_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    sv = _expected_rejection(
        source_file, "18.17.2", "18.17.2--if-else-production-statements_0_fail.sv",
    )
    result, ok = _evaluate_rejection_of_file(
        rst, sv, 1,
        "18.17.2--if-else-production-statements_0_fail.sv:23:20: error:"
        " reference to unresolved identifier 'switch' (§23.9)\n",
    )
    assert (ok, result["status"]) == (1, "pass")


def test_rejection_within_the_2023_number_of_a_renumbered_tag_evaluates_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: a soft constraint may not be specified on"
        " randc variable 'b' (§18.5.13.1)\n",
        "18.5.14",
    )
    assert (ok, result["status"]) == (1, "pass")


def test_rejection_under_the_number_a_renumbered_tag_prints_does_not_evaluate_as_a_pass(
    rst: ModuleType, source_file: SourceFile,
) -> None:
    result, ok = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: a static constraint block may not be"
        " declared here (§18.5.10)\n",
        "18.5.10",
    )
    assert (ok, result["status"]) == (0, "fail")


def test_the_tagged_clause_reaches_the_result(rst: ModuleType, source_file: SourceFile) -> None:
    result, _ = _evaluate_expected_rejection(
        rst, source_file, 1,
        "xfail.sv:1:1: error: enum has an x assignment (§6.19)\n",
        "6.19",
    )
    assert result["clause"] == "6.19"


def test_running_the_package_as_a_module_calls_main(
    exit_code_of_the_package: Callable[[Callable[[], object]], int | str | None],
) -> None:
    assert exit_code_of_the_package(MagicMock(side_effect=SystemExit(3))) == 3


def test_reports_the_output_of_a_passing_run(
    rst: ModuleType, capsys: pytest.CaptureFixture[str],
) -> None:
    mock_result = MagicMock(returncode=0, stdout="parsed\n", stderr="")
    with patch.object(rst.subprocess, "run", return_value=mock_result):
        rst.run_test("/fake/test.sv")
    assert "    exit status 0\n    stdout:\n      parsed\n" in (
        capsys.readouterr().out
    )
