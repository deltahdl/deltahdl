import itertools
from collections.abc import Iterable

import pytest

import job_logs

SHA = "a" * 40
GAP_IN_COUNT = "##[error]line 7 of delta::Count(int) is reached by no unit test"
EXITED = "##[error]Process completed with exit code 1."
DEAD_ALIAS = "src/a.h:3:5: type alias p_t is reached from no root"
DEAD_MEMBER = "src/a.h:9:2: data member S::m is reached from no root"
SPLIT_CHECK = "lint-scan${{ strategy.job-total > 1 && format('-shard-{0}', matrix.shard) || '' }}"
SPLITS = ("lint-shard-1", "lint-scan-shard-2", "lint-report")


def gtest(name: str, ending: str, lines: Iterable[str] = ()) -> list[str]:
    return [f"[ RUN      ] {name}", *lines, f"[{ending}] {name} (3 ms)"]


@pytest.mark.parametrize(
    ("signature", "expected"),
    [
        ("delta::Box::Size() const", "Size"),
        ("delta::(anonymous namespace)::Count(int)", "Count"),
        ("Make[abi:cxx11](int)", "Make"),
        ("main", "main"),
        ("bool delta::Shape<delta::Top, delta::Other(std::vector<int> const&)::$_0>(int)", "Shape"),
        ("void delta::Fill<std::string>(int)", "Fill"),
        ("delta::Pool<delta::Net>::Get(int) const", "Get"),
        ("delta::(anonymous namespace)::Find(int)::$_0::operator()(long) const", "Find"),
        ("delta::Box::ValueOf(int) const::'lambda'(int)::operator()(int) const", "ValueOf"),
        ("delta::Box::operator bool() const", "operator bool"),
        ("bool delta::operator<<int>(delta::Box<int> const&)", "operator<"),
        ("delta::operator<(delta::Box const&, delta::Box const&)", "operator<"),
        ("delta::operator<<(std::basic_ostream<char>&, delta::Box const&)", "operator<<"),
        ("delta::operator<=>(delta::Box<int> const&)", "operator<=>"),
        ("delta::Box::operator->() const", "operator->"),
        ("delta::Box::operator()(int) const", "operator()"),
    ],
)
def test_a_signature_is_cut_down_to_the_name_of_its_function(signature: str, expected: str) -> None:
    assert job_logs.bare_name(signature) == expected



@pytest.mark.parametrize(
    ("said", "function", "line"),
    [
        (GAP_IN_COUNT.removeprefix("##[error]"), "delta::Count(int)", 7),
        (
            "the condition at 3:9 in Added(int) is never true under the unit tests",
            "Added(int)",
            3,
        ),
        ("the unit export leaves out Added(int), which the binary maps", "Added(int)", None),
    ],
)
@pytest.mark.parametrize("path", ["src/a.cpp", None])
def test_what_a_gate_reports_is_read_with_its_function_line_and_file(
    said: str,
    function: str,
    line: int | None,
    path: str | None,
) -> None:
    report = job_logs.Report(said, function, line, path)
    assert job_logs.reports_in(["fine", f"##[error]{report}", EXITED]) == ([report], [])


def test_a_report_is_shown_with_its_file() -> None:
    report = job_logs.Report("a gap", "Added(int)", 3, "src/a.cpp")
    assert str(report) == "a gap [src/a.cpp]"


@pytest.mark.parametrize(
    ("lines", "own"),
    [
        (["##[error]the report lists no file", EXITED], "the report lists no file"),
        ([GAP_IN_COUNT, "##[error]something else"], "something else"),
        ([EXITED], "it failed without reporting anything, so it measured nothing"),
        ([], "it failed without reporting anything, so it measured nothing"),
        (
            [GAP_IN_COUNT.removeprefix("##[error]")],
            "it failed without reporting anything, so it measured nothing",
        ),
    ],
)
def test_a_gate_that_fails_for_anything_but_a_gap_says_what_it_failed_for(
    lines: list[str], own: str
) -> None:
    assert job_logs.reports_in(lines)[1] == [own]


def test_a_failed_test_is_shown_with_what_it_printed() -> None:
    log = [
        *gtest("A.Passes", "       OK "),
        *gtest("A.Fails", "  FAILED  ", ["expected 1", "actual 2"]),
        "[  FAILED  ] A.Fails",
    ]
    assert job_logs.failure_details(log) == [
        "1 failed test(s), every one listed:",
        "  A.Fails",
        *gtest("A.Fails", "  FAILED  ", ["expected 1", "actual 2"]),
    ]


def test_a_long_failure_is_cut_but_keeps_its_ending() -> None:
    log = gtest("A.Fails", "  FAILED  ", [f"line {number}" for number in range(100)])
    assert job_logs.failure_details(log)[2:] == [*log[:39], "    …", log[-1]]


def test_a_failure_of_forty_lines_is_shown_whole() -> None:
    log = gtest("A.Fails", "  FAILED  ", [f"line {number}" for number in range(38)])
    assert job_logs.failure_details(log)[2:] == log


def test_each_of_many_failures_is_shown_by_at_least_its_first_lines() -> None:
    log = [
        line for number in range(10) for line in gtest(f"A.Fails{number}", "  FAILED  ", ["a"] * 20)
    ]
    assert job_logs.failure_details(log)[11:25] == [*log[:11], "    …", log[21], log[22]]


def test_every_failed_test_is_named_however_many_there_are() -> None:
    log = [
        line for number in range(90) for line in gtest(f"A.Fails{number}", "  FAILED  ", ["a"] * 20)
    ]
    assert job_logs.failure_details(log)[1:91] == [f"  A.Fails{number}" for number in range(90)]


def test_the_output_of_many_failures_is_held_to_eighty_lines() -> None:
    log = [
        line for number in range(90) for line in gtest(f"A.Fails{number}", "  FAILED  ", ["a"] * 20)
    ]
    assert len(job_logs.failure_details(log)) == 1 + 90 + 80


def test_a_failure_whose_start_is_not_in_the_log_is_left_to_the_error_lines() -> None:
    assert job_logs.failure_details(
        ["[  FAILED  ] A.Fails (3 ms)", "##[error]Process completed with exit code 1."]
    ) == ["##[error]Process completed with exit code 1."]


@pytest.mark.parametrize(
    ("line", "shown"),
    [
        ("##[error]bad", True),
        ("src/a.cpp:3:4: error: bad", True),
        ("src/a.h:3: warning: bad", True),
        ("a.py:3: error: bad", True),
        ("/x/a.cc:1:1: fatal error: bad", True),
        ("src/a.cpp:3:4: note: why", False),
        ("Building a.cpp", False),
    ],
)
def test_a_job_that_ran_no_test_is_shown_by_its_error_lines(line: str, shown: bool) -> None:
    assert job_logs.failure_details([line]) == ([line] if shown else [])


def test_the_error_lines_are_held_to_eighty() -> None:
    assert len(job_logs.failure_details(["##[error]bad"] * 90)) == 80


def numbered(number: int, lines: Iterable[str]) -> list[str]:
    return [f"{number}: {line}" for line in lines]


def ctest(*told: tuple[int, str, str, list[str]]) -> list[str]:
    printed = [numbered(number, lines) for number, _, _, lines in told]
    return [
        *(line for lines in itertools.zip_longest(*printed) for line in lines if line),
        "The following tests FAILED:",
        "Errors while running CTest",
        *(f"\t{number:>3} - {name} ({ending})" for number, name, ending, _ in told),
        "##[error]Process completed with exit code 8.",
    ]


PLAIN = gtest("A.Fails", "  FAILED  ", ["expected 1", "actual 2"])
VALUED = [
    "[ RUN      ] P/A.Fails/0",
    "expected 1",
    "[  FAILED  ] P/A.Fails/0, where GetParam() = 8-byte object <01-00> (3 ms)",
]
CRASHED = ["[ RUN      ] A.Crashes", "a line"]
RUNNER = [
    "  \x1b[32mPASS\x1b[0m: alu",
    "      a.sv:1:1: error: expected",
    "  \x1b[31mFAIL\x1b[0m: fifo",
    "    expected 1",
    "supplemental-e2e-tests summary: 1/2 passed, 1 failed",
    "    shell: bash",
]


@pytest.mark.parametrize(
    ("log", "expected"),
    [
        (ctest((7, "P/A.Fails/0", "Failed", VALUED)), {"P/A.Fails/0": numbered(7, VALUED)}),
        (ctest((7, "P/A.Fails/a b", "Failed", VALUED)), {"P/A.Fails/a b": numbered(7, VALUED)}),
        (VALUED, {"P/A.Fails/0": VALUED}),
        ([*PLAIN, *VALUED], {"A.Fails": PLAIN, "P/A.Fails/0": VALUED}),
        (
            ctest((7, "A.Crashes", "SEGFAULT", CRASHED), (12, "A.Fails", "Failed", PLAIN)),
            {
                "A.Crashes": [*numbered(7, CRASHED), "7 - A.Crashes (SEGFAULT)"],
                "A.Fails": numbered(12, PLAIN),
            },
        ),
        (
            ctest((7, "A.Crashes", "Subprocess aborted", CRASHED)),
            {"A.Crashes": [*numbered(7, CRASHED), "7 - A.Crashes (Subprocess aborted)"]},
        ),
        (
            ctest((7, "A.Hangs", "Timeout", ["[ RUN      ] A.Hangs"])),
            {"A.Hangs": ["7: [ RUN      ] A.Hangs", "7 - A.Hangs (Timeout)"]},
        ),
        (ctest((7, "A.Missing", "Not Run", [])), {"A.Missing": ["7 - A.Missing (Not Run)"]}),
        (ctest((7, "A.Off", "Disabled", []), (8, "A.Skips", "Skipped", [])), {}),
        (RUNNER, {"fifo": RUNNER[2:4]}),
        (
            ["  \x1b[31mTIMEOUT\x1b[0m: 5.1--a.sv", "  \x1b[31mFAIL\x1b[0m: 5.2--b.sv"],
            {
                "5.1--a.sv": ["  \x1b[31mTIMEOUT\x1b[0m: 5.1--a.sv"],
                "5.2--b.sv": ["  \x1b[31mFAIL\x1b[0m: 5.2--b.sv"],
            },
        ),
        (["  FAIL: plain", "    said"], {"plain": ["  FAIL: plain", "    said"]}),
        ([*RUNNER[:2], "##[error]bad"], {}),
    ],
)
def test_every_failed_test_is_read_with_its_own_output(
    log: list[str], expected: dict[str, list[str]]
) -> None:
    assert job_logs.failed_tests(log) == expected


def test_a_job_that_failed_after_its_tests_passed_is_shown_by_its_error_lines() -> None:
    log = [*RUNNER[:2], "supplemental-e2e-tests summary: 1/1 passed, 0 failed", "##[error]bad"]
    assert job_logs.failure_details(log) == [RUNNER[1], "##[error]bad"]


@pytest.mark.parametrize(
    ("lines", "expected"),
    [
        ([f"  Dead: {DEAD_ALIAS}"], [("p_t", DEAD_ALIAS)]),
        (
            ["Findings: 2", f"  Dead: {DEAD_ALIAS}", f"  Dead: {DEAD_MEMBER}"],
            [("p_t", DEAD_ALIAS), ("S::m", DEAD_MEMBER)],
        ),
        (
            ["  Dead: src/a.h:4:1: member function template S::Get<T> is reached from no root"],
            [
                (
                    "S::Get<T>",
                    "src/a.h:4:1: member function template S::Get<T> is reached from no root",
                )
            ],
        ),
        (["Dead: nothing here", "Findings: 0"], []),
    ],
)
def test_each_definition_reached_from_no_root_is_read_with_its_name(
    lines: list[str], expected: list[tuple[str, str]]
) -> None:
    assert job_logs.dead_definitions(lines) == expected


def test_a_finding_of_a_kind_the_judge_does_not_know_raises() -> None:
    with pytest.raises(RuntimeError, match="add it to DEFINITION_KINDS"):
        job_logs.dead_definitions(["  Dead: src/a.h:1:1: concept C is reached from no root"])


def test_a_job_that_ran_no_test_is_shown_by_its_findings() -> None:
    log = ["Parsing", f"  Dead: {DEAD_ALIAS}", EXITED]
    assert job_logs.failure_details(log) == log[1:]


@pytest.mark.parametrize(
    ("lines", "expected"),
    [
        (
            [*gtest("A.Fails", "  FAILED  "), f"  Dead: {DEAD_ALIAS}"],
            [("A.Fails", "the test failed in a-job")],
        ),
        ([f"  Dead: {DEAD_ALIAS}", EXITED], [("p_t", DEAD_ALIAS)]),
        ([EXITED], [("a-job", "the job failed in ci")]),
    ],
)
def test_a_failed_job_is_held_by_its_tests_else_its_findings_else_itself(
    lines: list[str], expected: list[tuple[str, str]]
) -> None:
    assert job_logs.found_failures("ci", "a-job", lines, SHA, True) == [
        job_logs.Failure("ci", "a-job", name, said, SHA, True) for name, said in expected
    ]


@pytest.mark.parametrize(("path", "shown"), [("a.h", "gate: a gap [a.h]"), (None, "gate: a gap")])
def test_a_gap_is_shown_with_its_gate_and_its_file(path: str | None, shown: str) -> None:
    assert str(job_logs.Gap("gate", "a gap", "Added()", path, 3, SHA, SHA)) == shown


@pytest.mark.parametrize(
    ("said", "expected"),
    [
        ("line 7 of Added() is reached by no unit test", "line  of  is reached by no unit test"),
        (
            "the condition at 3:9 in Added() is never true under the unit tests",
            "the condition at :9 in  is never true under the unit tests",
        ),
        ("the unit export leaves out Added()", "the unit export leaves out "),
    ],
)
def test_what_a_gate_says_is_compared_without_its_line_and_function(
    said: str, expected: str
) -> None:
    assert job_logs.kind(job_logs.Report(said, "Added()", 7)) == expected


@pytest.mark.parametrize(
    ("listed", "job", "expected"),
    [
        ("build", "build", True),
        ("build", "build (3)", True),
        ("build (1)", "build (3)", False),
        ("build", "build-tests", False),
        ("test-${{ matrix.script }}", "test-lrm", True),
        ("test-${{ matrix.script }}", "lint", False),
        ("${{ matrix.a }}-${{ matrix.b }}-run", "x-y-run", True),
        ("a.b", "aXb", False),
        (SPLIT_CHECK, "lint-scan", True),
        (SPLIT_CHECK, "lint-scan-shard-07", True),
        (SPLIT_CHECK, "lint-report", False),
    ],
)
def test_a_skipped_matrix_job_stands_for_each_job_it_would_have_been(
    listed: str, job: str, expected: bool
) -> None:
    assert job_logs.may_stand_for(listed, job) is expected


@pytest.mark.parametrize(
    ("skipped", "endings", "expected"),
    [
        ("lint-shard-07", {"lint": "success"}, "lint"),
        ("lint-scan-shard-07", {"lint": "success"}, "lint"),
        ("lint-report", {"lint": "success"}, "lint"),
        ("lint-shard-07", {"lint": "failure"}, None),
        ("lint-shard-07", {"lint": None}, None),
        ("lint-shard-07", {}, None),
        ("lint", dict.fromkeys(SPLITS, "success"), "the jobs it was split into"),
        ("lint", {**dict.fromkeys(SPLITS, "success"), "lint-report": "failure"}, None),
        ("lint", {**dict.fromkeys(SPLITS, "success"), "lint-report": None}, None),
        ("lint", {"lint-tests-shard-1": "success"}, None),
        ("lint", {"lint": "success"}, None),
    ],
)
def test_a_skipped_job_names_what_did_its_work_once_all_of_that_passed(
    skipped: str, endings: dict[str, str | None], expected: str | None
) -> None:
    assert job_logs.stand_in(skipped, endings) == expected
