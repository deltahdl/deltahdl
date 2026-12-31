import subprocess
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from pathlib import Path
from types import ModuleType
from unittest.mock import MagicMock, patch

import pytest

CASE = Path("/cases/case.sv")


@contextmanager
def _files(rst: ModuleType, **texts: str) -> Iterator[None]:
    held = {f"/cases/case.{suffix}": text for suffix, text in texts.items()}
    with patch.object(rst, "text_of", lambda path: held.get(str(path))):
        yield


@contextmanager
def _command_line(*options: str) -> Iterator[None]:
    with (
        patch("sys.argv", ["run_supplemental_e2e_tests", *options]),
        patch.dict("os.environ", {"LANGUAGE": "C"}),
    ):
        yield


def _completed(
    stdout: str = "", stderr: str = "", returncode: int = 0,
) -> subprocess.CompletedProcess[str]:
    return subprocess.CompletedProcess(["deltahdl"], returncode, stdout, stderr)


def _outcome(
    rst: ModuleType, expected: str,
    result: subprocess.CompletedProcess[str], status: int = 0,
) -> tuple[bool, str]:
    outcome: tuple[bool, str] = rst.case_outcome(expected, result, status, None)
    return outcome


def test_returns_true_on_matching_output(rst: ModuleType) -> None:
    result = _completed("Hello, World!\n")
    assert _outcome(rst, "Hello, World!\n", result) == (True, "")


def test_returns_false_on_mismatched_output(rst: ModuleType) -> None:
    ok, _ = _outcome(rst, "expected output\n", _completed("wrong output\n"))
    assert not ok


def test_the_detail_holds_both_sides_of_a_mismatch(rst: ModuleType) -> None:
    detail = _outcome(rst, "expected output\n", _completed("wrong output\n"))[1]
    missing = [t for t in ("expected output", "wrong output")
               if t not in detail]
    assert not missing


def test_strips_trailing_newlines_before_comparing(rst: ModuleType) -> None:
    assert _outcome(rst, "output\n\n\n", _completed("output\n")) == (True, "")


def test_matches_a_diagnostic_written_only_to_standard_error(
    rst: ModuleType,
) -> None:
    result = _completed("", "error: syntax error\n")
    assert _outcome(rst, "error: syntax error\n", result) == (True, "")


def test_compares_standard_output_ahead_of_standard_error(rst: ModuleType) -> None:
    result = _completed("displayed\n", "error: rejected\n")
    assert _outcome(rst, "displayed\nerror: rejected\n", result) == (True, "")


def test_matches_a_reported_path_named_relative_to_the_repository(
    rst: ModuleType,
) -> None:
    named = rst.REPO_ROOT / "test" / "src" / "e2e" / "reject.sv"
    result = _completed("", f"{named}:3:1: error: rejected\n")
    assert _outcome(
        rst, "test/src/e2e/reject.sv:3:1: error: rejected\n", result,
    ) == (True, "")


def test_a_differing_status_fails_the_case(rst: ModuleType) -> None:
    assert not _outcome(rst, "ran\n", _completed("ran\n"), 1)[0]


def test_a_differing_status_is_named_in_the_detail(rst: ModuleType) -> None:
    detail = _outcome(rst, "ran\n", _completed("ran\n"), 1)[1]
    assert detail == "expected exit status 1, got 0"


def test_a_differing_artifact_fails_a_case_that_matches_otherwise(
    rst: ModuleType,
) -> None:
    outcome = rst.case_outcome("ran\n", _completed("ran\n"), 0, "dump.vcd differs")
    assert outcome == (False, "dump.vcd differs")


def test_a_blank_line_names_no_argument(rst: ModuleType) -> None:
    with _files(rst, args="--lint-only\n\n--dump-ir\n"):
        command = rst.command_line(CASE)
    assert command[2:] == ["--lint-only", "--dump-ir"]


def test_a_case_without_an_args_file_runs_the_source_path_alone(
    rst: ModuleType,
) -> None:
    with _files(rst):
        assert rst.command_line(CASE) == [str(rst.BINARY), "/cases/case.sv"]


def test_a_case_marked_nosource_runs_its_arguments_without_the_source_path(
    rst: ModuleType,
) -> None:
    with _files(rst, nosource="", args="--lint-only\n"):
        assert rst.command_line(CASE) == [str(rst.BINARY), "--lint-only"]


def test_a_case_marked_nosource_without_arguments_runs_the_binary_alone(
    rst: ModuleType,
) -> None:
    with _files(rst, nosource=""):
        assert rst.command_line(CASE) == [str(rst.BINARY)]


def test_a_case_without_an_exit_file_passes_on_status_zero(rst: ModuleType) -> None:
    with _files(rst):
        status = rst.expected_status(CASE)
    assert _outcome(rst, "ran\n", _completed("ran\n"), status) == (True, "")


@pytest.mark.parametrize("returncode", [3, -11])
def test_a_case_without_an_exit_file_fails_on_any_other_status(
    rst: ModuleType, returncode: int,
) -> None:
    with _files(rst):
        status = rst.expected_status(CASE)
    result = _completed("ran\n", returncode=returncode)
    assert _outcome(rst, "ran\n", result, status) == (
        False, f"expected exit status 0, got {returncode}",
    )


def test_a_malformed_exit_file_is_named_in_the_detail(rst: ModuleType) -> None:
    with _files(rst, exit="yes\n"), pytest.raises(
        ValueError, match="^/cases/case.exit: expected an exit status, got 'yes'$",
    ):
        rst.expected_status(CASE)


def test_a_negative_status_is_accepted(rst: ModuleType) -> None:
    with _files(rst, exit="-1\n"):
        assert rst.expected_status(CASE) == -1


def _run_before(
    rst: ModuleType, run: MagicMock, *arguments: str,
) -> str | None:
    with patch.object(rst.subprocess, "run", run):
        detail: str | None = rst.run_before(CASE, list(arguments), "/work")
    return detail


def test_a_blank_line_names_no_earlier_argument(rst: ModuleType) -> None:
    with _files(rst, before="--precompile-into\n\ncells\n"):
        lines = rst.lines_of(CASE.with_suffix(".before"))
    assert lines == ["--precompile-into", "cells"]


def test_an_earlier_invocation_runs_the_source_with_its_arguments(
    rst: ModuleType,
) -> None:
    run = MagicMock(return_value=_completed())
    _run_before(rst, run, "--precompile-into", "cells")
    assert (run.call_args.args[0], run.call_args.kwargs["cwd"]) == (
        [str(rst.BINARY), "/cases/case.sv", "--precompile-into", "cells"],
        "/work",
    )


def test_an_earlier_invocation_that_succeeds_gives_no_detail(
    rst: ModuleType,
) -> None:
    assert _run_before(rst, MagicMock(return_value=_completed())) is None


def test_a_failing_earlier_invocation_is_named_in_the_detail(
    rst: ModuleType,
) -> None:
    run = MagicMock(return_value=_completed("compiled\n", returncode=1))
    assert _run_before(rst, run) == "case.before: exited 1\ncompiled\n"


def test_an_earlier_invocation_that_times_out_fails_the_case(
    rst: ModuleType,
) -> None:
    run = MagicMock(side_effect=subprocess.TimeoutExpired("deltahdl", 30))
    assert _run_before(rst, run) == "case.before: TIMEOUT"


def test_the_output_of_an_earlier_invocation_is_reported(
    rst: ModuleType, capsys: pytest.CaptureFixture[str],
) -> None:
    _run_before(rst, MagicMock(return_value=_completed("compiled\n")))
    assert "    stdout:\n      compiled\n" in capsys.readouterr().out


def _artifact_detail(
    rst: ModuleType, written: str | None, recorded: str | None,
) -> str | None:
    held = {
        "/work/dump.vcd": written, "/cases/case.artifact.expected": recorded,
    }
    with patch.object(rst, "text_of", lambda path: held[str(path)]):
        detail: str | None = rst.compare_artifact(CASE, Path("dump.vcd"), "/work")
    return detail


def test_a_differing_artifact_is_named_in_the_detail(rst: ModuleType) -> None:
    assert _artifact_detail(rst, "written\n", "recorded\n") == (
        "dump.vcd expected:\nrecorded\ngot:\nwritten\n"
    )


def test_an_artifact_that_matches_gives_no_detail(rst: ModuleType) -> None:
    assert _artifact_detail(rst, "same\n", "same\n") is None


_VCD_HEADER = (
    "$date\n  {}\n$end\n"
    "$version\n  DeltaHDL 0.1.0\n$end\n"
    "$timescale 1ns $end\n"
    "$enddefinitions $end\n"
)


def test_a_date_section_may_differ_without_failing_the_case(rst: ModuleType) -> None:
    assert _artifact_detail(
        rst,
        _VCD_HEADER.format("June 25, 1989 09:24:35"),
        _VCD_HEADER.format("May 2, 2026 11:00:00"),
    ) is None


def test_a_difference_past_the_date_section_still_fails_the_case(
    rst: ModuleType,
) -> None:
    assert _artifact_detail(
        rst,
        _VCD_HEADER.format("June 25, 1989 09:24:35")
        + "$var wire 1 ! clk $end\n",
        _VCD_HEADER.format("May 2, 2026 11:00:00"),
    ) is not None


def test_a_file_the_run_did_not_write_is_named_in_the_detail(
    rst: ModuleType,
) -> None:
    assert _artifact_detail(rst, None, "recorded\n") == (
        "dump.vcd: the run wrote no such file"
    )


def test_an_artifact_without_a_recorded_copy_is_named_in_the_detail(
    rst: ModuleType,
) -> None:
    assert _artifact_detail(rst, "written\n", None) == (
        "case.artifact.expected: no recorded contents for dump.vcd"
    )


def test_an_artifact_file_names_the_file_to_compare(rst: ModuleType) -> None:
    with _files(rst, artifact="dump.vcd\n"):
        assert rst.artifact_name(CASE) == Path("dump.vcd")


def test_a_case_without_an_artifact_file_judges_the_text_alone(
    rst: ModuleType,
) -> None:
    with _files(rst):
        assert rst.artifact_name(CASE) is None


@pytest.mark.parametrize(("text", "count"), [("\n", 0), ("one.vcd\ntwo.vcd\n", 2)])
def test_an_artifact_file_not_naming_one_file_is_named_in_the_detail(
    rst: ModuleType, text: str, count: int,
) -> None:
    with _files(rst, artifact=text), pytest.raises(
        ValueError,
        match=f"^/cases/case.artifact: expected one file name, got {count}$",
    ):
        rst.artifact_name(CASE)


def test_a_shared_library_on_macos_is_a_dylib(rst: ModuleType) -> None:
    with patch.object(rst.sys, "platform", "darwin"):
        assert rst.shared_library_extension() == ".dylib"


def test_a_shared_library_elsewhere_is_an_so(rst: ModuleType) -> None:
    with patch.object(rst.sys, "platform", "linux"):
        assert rst.shared_library_extension() == ".so"


def test_running_the_package_as_a_module_calls_main(
    exit_code_of_the_package: Callable[[Callable[[], object]], int | str | None],
) -> None:
    assert exit_code_of_the_package(MagicMock(side_effect=SystemExit(3))) == 3


def test_a_library_on_macos_leaves_the_tools_symbols_to_load_time(
    rst: ModuleType,
) -> None:
    with patch.object(rst.sys, "platform", "darwin"):
        command = rst.library_command(Path("a.c"), Path("a.dylib"))
    assert "-Wl,-undefined,dynamic_lookup" in command


def test_a_library_elsewhere_needs_no_flag_for_the_tools_symbols(
    rst: ModuleType,
) -> None:
    with patch.object(rst.sys, "platform", "linux"):
        command = rst.library_command(Path("a.c"), Path("a.so"))
    assert "-Wl,-undefined,dynamic_lookup" not in command


def test_a_library_sees_the_tools_headers(rst: ModuleType) -> None:
    command = rst.library_command(Path("a.c"), Path("a.so"))
    assert str(rst.REPO_ROOT / "src" / "simulator") in command


def _build_library(
    rst: ModuleType, returncode: int = 0, source: Path | None = Path("/cases/case.c"),
) -> tuple[str | None, MagicMock]:
    run = MagicMock(return_value=_completed("", "cc said no\n", returncode))
    with (
        patch.object(rst, "library_source", return_value=source),
        patch.object(rst.subprocess, "run", run),
    ):
        detail: str | None = rst.build_case_library(CASE, "/work")
    return detail, run


def test_the_library_is_built_from_the_case_source(rst: ModuleType) -> None:
    _, run = _build_library(rst)
    assert run.call_args.args[0][-1] == "/cases/case.c"


def test_the_library_is_named_after_the_case(rst: ModuleType) -> None:
    command = _build_library(rst)[1].call_args.args[0]
    assert command[command.index("-o") + 1] == (
        f"/work/case{rst.shared_library_extension()}"
    )


def test_a_library_that_builds_gives_no_detail(rst: ModuleType) -> None:
    assert _build_library(rst)[0] is None


def test_a_library_that_does_not_build_is_named_in_the_detail(
    rst: ModuleType,
) -> None:
    assert _build_library(rst, 1)[0] == "case.c: cc exited 1\ncc said no\n"


def test_a_case_without_a_library_source_builds_nothing(rst: ModuleType) -> None:
    assert not _build_library(rst, source=None)[1].called


def test_the_output_of_a_library_build_is_reported(
    rst: ModuleType, capsys: pytest.CaptureFixture[str],
) -> None:
    _build_library(rst)
    assert "    stderr:\n      cc said no\n" in capsys.readouterr().out


@pytest.mark.parametrize(("wanted", "files", "library", "needed"), [
    (False, None, None, False),
    (True, None, None, True),
    (False, Path("/cases/case.files"), None, True),
    (False, None, Path("/cases/case.c"), True),
])
def test_a_case_needs_a_directory_for_whatever_it_puts_there(
    rst: ModuleType, wanted: bool, files: Path | None, library: Path | None,
    needed: bool,
) -> None:
    with (
        patch.object(rst, "case_files", return_value=files),
        patch.object(rst, "library_source", return_value=library),
    ):
        assert rst.needs_work_dir(CASE, wanted) is needed


def test_the_case_files_are_copied_before_the_library_is_built(
    rst: ModuleType,
) -> None:
    steps = MagicMock()
    with (
        patch.object(rst, "copy_case_files", steps.copy),
        patch.object(rst, "build_case_library", steps.build),
    ):
        rst.prepare_work_dir(CASE, "/work")
    assert [name for name, _, _ in steps.method_calls] == ["copy", "build"]


def _run_main(
    rst: ModuleType, outcomes: dict[str, tuple[bool, str]],
    run_test: MagicMock | None = None,
    options: tuple[str, ...] = (),
) -> int | str | None:
    pairs = [(Path(f"{n}.sv"), Path(f"{n}.expected")) for n in outcomes]
    with (
        _command_line(*options),
        patch.object(rst, "check_binary"),
        patch.object(rst, "collect_tests", return_value=pairs),
        patch.object(
            rst, "run_test",
            run_test or MagicMock(side_effect=list(outcomes.values())),
        ),
        pytest.raises(SystemExit) as raised,
    ):
        rst.main()
    return raised.value.code


def test_all_passing_exits_zero(rst: ModuleType) -> None:
    assert _run_main(rst, {"fail": (True, ""), "hello": (True, "")}) == 0


def test_two_failing_cases_exit_one(rst: ModuleType) -> None:
    assert _run_main(rst, {"fail": (False, "a"), "hello": (False, "b")}) == 1


def test_no_pairs_exits_one(rst: ModuleType) -> None:
    assert _run_main(rst, {}) == 1


def test_prints_detail_on_failure(
    rst: ModuleType, capsys: pytest.CaptureFixture[str],
) -> None:
    _run_main(rst, {"bad": (False, "expected:\nright\n")})
    assert "    expected:\n    right\n" in capsys.readouterr().out


def test_the_summary_counts_the_cases_that_passed_and_failed(
    rst: ModuleType, capsys: pytest.CaptureFixture[str],
) -> None:
    _run_main(rst, {"bad": (False, "no"), "good": (True, "")})
    assert "supplemental-e2e-tests summary: 1/2 passed, 1 failed" in (
        capsys.readouterr().out
    )


def test_each_case_runs_between_its_start_and_end_markers(rst: ModuleType) -> None:
    events: list[tuple[str, str]] = []

    def run_test(sv_path: Path, _expected: Path) -> tuple[bool, str]:
        events.append(("run", sv_path.stem))
        return True, ""

    with patch.object(rst, "write_case_marker",
                      side_effect=lambda event, name: events.append((event, name))):
        _run_main(rst, {"fail": (True, ""), "hello": (True, "")},
                  MagicMock(side_effect=run_test))
    assert events == [
        ("start", "fail"), ("run", "fail"), ("end", "fail"),
        ("start", "hello"), ("run", "hello"), ("end", "hello"),
    ]


def _cases_run(rst: ModuleType, *options: str) -> list[str]:
    run_test = MagicMock(return_value=(True, ""))
    _run_main(rst, dict.fromkeys("abcde", (True, "")), run_test, options)
    return [call.args[0].stem for call in run_test.call_args_list]


def test_every_case_runs_when_no_shard_is_named(rst: ModuleType) -> None:
    assert _cases_run(rst) == ["a", "b", "c", "d", "e"]


@pytest.mark.parametrize(
    ("text", "cases"),
    [("0/3", ["a", "d"]), ("1/3", ["b", "e"]), ("2/3", ["c"])],
)
def test_a_shard_runs_its_own_share_of_the_cases(
    rst: ModuleType, text: str, cases: list[str],
) -> None:
    assert _cases_run(rst, "--shard", text) == cases


def test_a_shard_that_holds_no_case_exits_one(rst: ModuleType) -> None:
    assert _run_main(rst, {"a": (True, "")}, options=("--shard", "1/2")) == 1


@pytest.mark.parametrize("text", ["3/3", "0/0", "1", "-1/3", "a/b"])
def test_text_that_names_no_shard_is_quoted_in_the_error(
    rst: ModuleType, text: str,
) -> None:
    with pytest.raises(rst.argparse.ArgumentTypeError, match=f"got '{text}'$"):
        rst.shard(text)
