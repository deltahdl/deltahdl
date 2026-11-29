from assert_tests_are_in_their_tier import (
    first_path,
    integration_findings,
    proof_findings,
    read_trace,
    strace_filter,
    unit_findings,
    unmarked_cases,
    OUTSIDE_CALLS,
)

from .strace_lines import OPEN_A_FILE, case_lines, outside, ran

START_A_PROGRAM = outside("execve", '"/bin/true", ["/bin/true"], 0x0')
LOAD_A_LIBRARY = outside("openat", 'AT_FDCWD, "/b/libproof.so", O_RDONLY')
OPEN_A_SOCKET = outside("socket", "AF_UNIX, SOCK_STREAM, 0")


def test_the_filter_names_write_and_every_outside_call() -> None:
    assert strace_filter().split(",") == ["write", *OUTSIDE_CALLS]


def test_arguments_without_a_quoted_path_give_no_path() -> None:
    assert first_path("AF_UNIX, SOCK_STREAM, 0") == ""


def test_a_case_gtest_ran_without_a_marker_is_unmarked() -> None:
    assert unmarked_cases(read_trace([ran("S.B")])) == ["S.B"]


def test_a_unit_case_calling_outside_names_the_case_and_the_call() -> None:
    trace = read_trace(case_lines("S.A", OPEN_A_FILE))
    assert unit_findings(trace) == [
        'S.A calls openat(AT_FDCWD, "data.txt", O_RDONLY) = 3'
    ]


def test_an_integration_case_calling_nothing_outside_is_reported() -> None:
    trace = read_trace([*case_lines("S.A", OPEN_A_FILE), *case_lines("S.B")])
    assert integration_findings(trace) == [
        "S.B uses nothing outside its process"
    ]


def test_a_proof_showing_all_four_uses_has_no_findings() -> None:
    lines = case_lines(
        "P.All", OPEN_A_FILE, START_A_PROGRAM, LOAD_A_LIBRARY, OPEN_A_SOCKET,
    )
    assert proof_findings(read_trace(lines)) == []


def test_a_proof_missing_every_use_names_all_four() -> None:
    assert proof_findings(read_trace(case_lines("P.None"))) == [
        "the trace shows no file opened",
        "the trace shows no program started",
        "the trace shows no shared library loaded",
        "the trace shows no socket opened",
    ]
