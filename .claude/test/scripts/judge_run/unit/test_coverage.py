import itertools
import re
from collections.abc import Callable, Iterable
from typing import Any

import pytest

import judge_run

SHA = "a" * 40
UNIT, INTEGRATION, E2E = judge_run.TIERS
GAP_IN_COUNT = "##[error]line 7 of delta::Count(int) is reached by no unit test"
EXITED = "##[error]Process completed with exit code 1."
SOURCE = """namespace delta {

class Box {
 public:
  int Size() const {
    return size_;
  }
  int size_ = 0;
};

int Count(int a) {
  // one way out
  if (a) {
    return 1;
  }

  do while (a) {
    --a;
  }
  return 2;
}

static const int kTable[] = {
  1,
};
int total = 0;
}
"""
DIFF = """diff --git a/src/a.cpp b/src/a.cpp
--- a/src/a.cpp
+++ b/src/a.cpp
@@ -1 +1,2 @@
-old
+new
+more
@@ -5,0 +7 @@ void f()
+seven
@@ -9,2 +10,0 @@
-nine
-ten
diff --git a/gone.cpp b/gone.cpp
--- a/gone.cpp
+++ /dev/null
@@ -1 +0,0 @@
-gone
diff --git a/b.h b/b.h
--- a/b.h
+++ b/b.h
@@ -3 +3 @@
-a
+int Added(int a);
"""


def gtest(name: str, ending: str, lines: Iterable[str] = ()) -> list[str]:
    return [f"[ RUN      ] {name}", *lines, f"[{ending}] {name} (3 ms)"]


@pytest.fixture(name="diffed")
def fixture_diffed(
    monkeypatch: pytest.MonkeyPatch,
) -> Callable[..., tuple[judge_run.Push, list[list[str]]]]:
    def push(diff: str = DIFF, source: str = SOURCE) -> tuple[judge_run.Push, list[list[str]]]:
        asked: list[list[str]] = []

        def answer(arguments: list[str]) -> str:
            asked.append(arguments[1:])
            return diff if arguments[1] == "diff" else source

        monkeypatch.setattr(judge_run, "run", answer)
        return judge_run.Push(SHA, "base"), asked

    return push


@pytest.fixture(name="history")
def fixture_history(monkeypatch: pytest.MonkeyPatch) -> Callable[..., list[dict[str, Any]]]:
    def serve(*runs: dict[str, str], logs: dict[str, str] | None = None) -> list[dict[str, Any]]:
        jobs = {
            number: [
                {"id": name, "name": name, "conclusion": conclusion}
                for name, conclusion in run.items()
            ]
            for number, run in enumerate(runs)
        }
        monkeypatch.setattr(
            judge_run, "job_log", lambda slug, job_id: [(logs or {}).get(job_id, GAP_IN_COUNT)]
        )
        monkeypatch.setattr(judge_run, "finished_jobs", lambda slug, run_id: jobs[run_id])
        return [{"databaseId": number, "headSha": f"sha{number}"} for number in jobs]

    return serve


@pytest.fixture(name="reported")
def fixture_reported(
    monkeypatch: pytest.MonkeyPatch,
) -> Callable[..., tuple[list[judge_run.Report], list[str]]]:
    def read(*lines: str) -> tuple[list[judge_run.Report], list[str]]:
        monkeypatch.setattr(judge_run, "job_log", lambda slug, job_id: list(lines))
        return judge_run.gate_reports("owner/name", {"id": 5, "name": UNIT})

    return read


def test_the_lines_a_push_added_are_read_from_its_diff(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]],
) -> None:
    assert diffed()[0].added == {"src/a.cpp": {1, 2, 7}, "b.h": {3}}


def test_the_text_a_push_added_is_read_from_its_diff(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]],
) -> None:
    assert diffed()[0].text == {"src/a.cpp": ["new", "more", "seven"], "b.h": ["int Added(int a);"]}


def test_a_place_in_a_diff_that_cannot_be_read_raises(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]],
) -> None:
    with pytest.raises(
        RuntimeError,
        match="^git diff printed '@@ somewhere @@', a place judge_run.py does not read$",
    ):
        diffed("+++ b/a.cpp\n@@ somewhere @@\n")


def test_a_file_is_read_once_at_the_pushed_commit(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]],
) -> None:
    push, asked = diffed()
    assert (
        (push.source("a.h"), push.source("a.h"), asked[1:])
        == (SOURCE, SOURCE, [["show", f"{SHA}:a.h"]])
    )


@pytest.mark.parametrize(("name", "expected"), [
    ("Added", True), ("seven", False), ("Add", False), ("gone", False),
])
def test_a_function_is_added_when_the_push_wrote_its_name_with_a_call_bracket(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]], name: str, expected: bool
) -> None:
    assert diffed()[0].adds_function(name) is expected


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
    assert judge_run.bare_name(signature) == expected


@pytest.mark.parametrize(
    ("line", "expected"),
    [
        ("int Count(int a) {", "Count"),
        ("void Box::Fill(int a) {", "Fill"),
        ("  std::vector<int> *Make(", "Make"),
        ("int Count(int a);", None),
        ("return Count(a)", None),
        ("  } else if (a) {", None),
        ("  do while (a) {", None),
        ("int total = 0", None),
    ],
)
def test_a_line_that_starts_a_function_names_it(line: str, expected: str | None) -> None:
    assert judge_run.header_name(line) == expected


@pytest.mark.parametrize(
    ("number", "expected"),
    [
        (5, "Size"),
        (6, "Size"),
        (7, "Size"),
        (8, ""),
        (11, "Count"),
        (12, "Count"),
        (14, "Count"),
        (15, "Count"),
        (16, "Count"),
        (18, "Count"),
        (20, "Count"),
        (21, "Count"),
        (24, None),
        (26, None),
        (99, None),
        (2, None),
    ],
)
def test_the_function_around_a_line_is_found_by_its_indentation(
    number: int, expected: str | None
) -> None:
    assert judge_run.enclosing_function(SOURCE, number) == expected


def test_what_stands_at_the_margin_inside_a_function_does_not_end_it() -> None:
    assert (
        judge_run.enclosing_function("int Count(int a) {\n#ifdef A\n// why\n  a;\n}\n", 4)
        == "Count"
    )


def test_a_line_with_only_blank_ones_above_is_in_no_function() -> None:
    assert judge_run.enclosing_function("\n\n", 2) is None


@pytest.mark.parametrize(("source", "number", "expected"), [
    ("int Count(\n    int a) {\n  return 1;\n}\n", 3, True),
    ("int Count(\n    int a) {\n  return 1;\n}\n", 2, True),
    ("int Count(\n    int a) {\n  return 1;\n}\n", 4, True),
    ("int Count(\n    int a) {\n  return 1;\n}\n\n", 5, False),
    ("int\nCount(int a)\n{\n  a;\n}\n", 4, True),
    ("int Count(int a) {\n  if (a) {\n  }\nint b;\n}\n", 4, True),
    ("int Other(\n    int a) {\n  return Count(1);\n}\n", 3, False),
    ("int Other() {\n  if (Count(1)) {\n    a;\n  }\n}\n", 3, False),
    ("int Other() {\n  } else if (Count(1)) {\n    a;\n  }\n}\n", 3, False),
    ("int Count(int a);\n\nint Other() {\n  a;\n}\n", 2, False),
    ("int Count(int a);\n\nint Other() {\n  a;\n}\n", 4, False),
    ("class Box {\n  int a;\n  int Count(int a);\n};\n", 2, False),
    ("namespace {\n\nint Other() { return Count(1); }\n}\n", 2, False),
    ("// int Count(int a) {\n\nint b;\n", 2, False),
    ("/* int Count(int a) {\n */\nint b;\n", 3, False),
    ("#define A int Count(int a) {\n\nint b;\n", 2, False),
    ("int Count(int a) {\n  b = \"}\";\n  c = '}';\n  a;\n}\n", 4, True),
    ("}\nint Count(int a)\n{\n  a;\n}\n", 4, True),
    ("int Count(int a) {\n  return 1;\n} int Other() {\n  a;\n}\n", 3, True),
    ("int Count(int a) {\n  return 1;\n} int Other() {\n  a;\n}\n", 4, False),
])
def test_a_line_is_tied_to_a_function_only_when_its_body_spans_the_line(
    source: str, number: int, expected: bool
) -> None:
    assert judge_run.encloses(source, number, re.compile(r"\bCount\s*\(")) is expected


@pytest.mark.parametrize(
    ("number", "signature", "expected"),
    [
        (14, "delta::Count(int)", "a.cpp"),
        (14, "Count(int)", "a.cpp"),
        (14, "delta::Recount(int)", None),
        (14, "delta::Box::Size() const", None),
        (6, "delta::Box::Size() const", "a.cpp"),
        (8, "delta::Box::Size() const", None),
        (26, "delta::Recount(int)", None),
        (9, "delta::Count(int)", None),
    ],
)
def test_a_gap_belongs_to_the_push_when_the_push_wrote_that_line_of_that_function(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]],
    number: int,
    signature: str,
    expected: str | None,
) -> None:
    push = diffed("+++ b/a.cpp\n@@ -0,0 +10,99 @@\n@@ -0,0 +6 @@\n@@ -0,0 +8 @@\n")[0]
    assert push.gap_file(number, signature) == expected


def test_a_gap_outside_any_function_belongs_to_the_push_when_its_header_names_the_function(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]],
) -> None:
    push = diffed("+++ b/a.cpp\n@@ -0,0 +3 @@\n", "int Count(\n    int a) {\nint b = 1;\n}\n")[0]
    assert push.gap_file(3, "delta::Count(int)") == "a.cpp"


@pytest.mark.parametrize("added", ["", "using delta::Count;", '#include "count.h"'])
def test_a_gap_on_a_line_outside_every_body_belongs_to_no_file_that_calls_the_function(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]], added: str
) -> None:
    source = f"namespace {{\n{added}\nint Other() {{\n  return Count(1);\n}}\n}}\n"
    push = diffed("+++ b/a.cpp\n@@ -0,0 +2 @@\n", source)[0]
    assert push.gap_file(2, "delta::Count(int)") is None


@pytest.mark.parametrize(("path", "expected"), [
    ("src/a.cpp", "src/a.cpp"),
    ("src/a.h", "src/a.h"),
    ("src/simulator/latest/a.cpp", "src/simulator/latest/a.cpp"),
    ("src/a.py", None),
    ("test/src/unit/a.cpp", None),
    (".claude/test/a.cpp", None),
    ("third_party/a.cpp", None),
])
def test_a_gap_belongs_only_to_a_file_the_tier_gates_measure(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]], path: str, expected: str | None
) -> None:
    push = diffed(f"+++ b/{path}\n@@ -0,0 +2 @@\n", "int Count(int a) {\n  return 1;\n}\n")[0]
    assert push.gap_file(2, "delta::Count(int)") == expected


def test_the_bodies_of_a_file_are_found_once_however_many_lines_are_asked_about() -> None:
    judge_run.open_bodies.cache_clear()
    for number in (1, 2, 3):
        judge_run.encloses("int Count(int a) {\n  return 1;\n}\n", number, re.compile("Count"))
    assert judge_run.open_bodies.cache_info().misses == 1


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
def test_what_a_gate_reports_is_read_with_its_function_and_line(
    reported: Callable[..., tuple[list[judge_run.Report], list[str]]],
    said: str,
    function: str,
    line: int | None,
) -> None:
    assert reported("fine", f"##[error]{said}", EXITED) == (
        [judge_run.Report(said, function, line)],
        [],
    )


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
    reported: Callable[..., tuple[list[judge_run.Report], list[str]]], lines: list[str], own: str
) -> None:
    assert reported(*lines)[1] == [own]


@pytest.mark.parametrize(
    ("function", "line", "path", "added"),
    [
        ("delta::Count(int)", 7, None, False),
        ("Added(int)", 3, "b.h", True),
        ("Added(int)", None, None, True),
        ("Count(int)", None, None, False),
    ],
)
def test_a_gap_is_charged_to_the_push_when_it_is_on_what_the_push_added(
    diffed: Callable[..., tuple[judge_run.Push, list[list[str]]]],
    function: str,
    line: int | None,
    path: str | None,
    added: bool,
) -> None:
    push = diffed(source="int Added(\n    int a) {\n  a;\n}\n")[0]
    report = judge_run.Report("a gap", function, line)
    charged = judge_run.Gap("gate", "a gap", function, path, line, SHA, SHA)
    assert judge_run.new_gaps(push, "gate", [report]) == ([charged] if added else [])


@pytest.mark.parametrize(("runs", "expected"), [
    ([{"a": "failure"}] * 5, {"a"}),
    ([{"a": "failure"}] * 4, set()),
    ([{"a": "failure"}] * 4 + [{"a": "success"}], set()),
    ([{"a": "failure"}] * 4 + [{"a": "skipped"}], {"a"}),
    ([{"a": "skipped"}] * 5, set()),
    ([{"a": "timed_out", "b": "failure"}] * 4 + [{"a": "startup_failure", "b": "success"}], {"a"}),
    ([{"a": "failure"}] * 5 + [{"a": "success"}], {"a"}),
    ([{"a": "success"}] * 5, set()),
])
def test_a_job_already_fails_on_main_when_none_of_the_last_five_runs_passed_it(
    history: Callable[..., list[dict[str, Any]]], runs: list[dict[str, Any]], expected: set[str]
) -> None:
    assert judge_run.preexisting("owner/name", history(*runs)) == expected


@pytest.mark.parametrize(("runs", "expected"), [
    ([{UNIT: "success"}, {UNIT: "success"}], "sha0"),
    ([{UNIT: "failure"}], "sha0"),
    ([{UNIT: "skipped"}, {E2E: "skipped"}, {INTEGRATION: "failure"}], "sha2"),
    ([{"another": "skipped"}], "sha0"),
    ([{UNIT: "skipped"}], f"{SHA}~1"),
    ([], f"{SHA}~1"),
    ([{UNIT: "cancelled"}, {UNIT: "failure"}], "sha1"),
    ([{UNIT: "success", E2E: "cancelled"}, {UNIT: "failure", E2E: "timed_out"}], "sha1"),
])
def test_coverage_is_judged_against_the_last_run_that_measured_it(
    history: Callable[..., list[dict[str, Any]]], runs: list[dict[str, Any]], expected: str
) -> None:
    assert judge_run.coverage_base("owner/name", SHA, history(*runs)) == expected


@pytest.mark.parametrize("said", [EXITED, "##[error]the coverage report lists no file"])
def test_a_gate_that_failed_before_it_measured_is_passed_over_for_the_run_before(
    history: Callable[..., list[dict[str, Any]]], said: str
) -> None:
    runs = history({UNIT: "failure", E2E: "failure"}, {UNIT: "failure"}, logs={E2E: said})
    assert judge_run.coverage_base("owner/name", SHA, runs) == "sha1"


def test_the_jobs_of_a_finished_run_are_asked_for_once(monkeypatch: pytest.MonkeyPatch) -> None:
    asked: list[int] = []

    def answer(slug: str, run_id: int) -> list[dict[str, str]]:
        asked.append(run_id)
        return [{"name": f"a job of {slug} {run_id}"}]

    monkeypatch.setattr(judge_run, "jobs_of", answer)
    listed = [
        judge_run.finished_jobs("owner/asked-once", run_id)[0]["name"] for run_id in (1, 2, 1)
    ]
    assert (
        (listed, asked)
        == ([f"a job of owner/asked-once {run_id}" for run_id in (1, 2, 1)], [1, 2])
    )


def test_a_failed_test_is_shown_with_what_it_printed() -> None:
    log = [
        *gtest("A.Passes", "       OK "),
        *gtest("A.Fails", "  FAILED  ", ["expected 1", "actual 2"]),
        "[  FAILED  ] A.Fails",
    ]
    assert judge_run.failure_details(log) == [
        "1 failed test(s), every one listed:",
        "  A.Fails",
        *gtest("A.Fails", "  FAILED  ", ["expected 1", "actual 2"]),
    ]


def test_a_long_failure_is_cut_but_keeps_its_ending() -> None:
    log = gtest("A.Fails", "  FAILED  ", [f"line {number}" for number in range(100)])
    assert judge_run.failure_details(log)[2:] == [*log[:39], "    …", log[-1]]


def test_a_failure_of_forty_lines_is_shown_whole() -> None:
    log = gtest("A.Fails", "  FAILED  ", [f"line {number}" for number in range(38)])
    assert judge_run.failure_details(log)[2:] == log


def test_each_of_many_failures_is_shown_by_at_least_its_first_lines() -> None:
    log = [
        line for number in range(10) for line in gtest(f"A.Fails{number}", "  FAILED  ", ["a"] * 20)
    ]
    assert judge_run.failure_details(log)[11:25] == [*log[:11], "    …", log[21], log[22]]


def test_every_failed_test_is_named_however_many_there_are() -> None:
    log = [
        line for number in range(90) for line in gtest(f"A.Fails{number}", "  FAILED  ", ["a"] * 20)
    ]
    assert judge_run.failure_details(log)[1:91] == [f"  A.Fails{number}" for number in range(90)]


def test_the_output_of_many_failures_is_held_to_eighty_lines() -> None:
    log = [
        line for number in range(90) for line in gtest(f"A.Fails{number}", "  FAILED  ", ["a"] * 20)
    ]
    assert len(judge_run.failure_details(log)) == 1 + 90 + 80


def test_a_failure_whose_start_is_not_in_the_log_is_left_to_the_error_lines() -> None:
    assert judge_run.failure_details(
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
    assert judge_run.failure_details([line]) == ([line] if shown else [])


def test_the_error_lines_are_held_to_eighty() -> None:
    assert len(judge_run.failure_details(["##[error]bad"] * 90)) == 80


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
    assert judge_run.failed_tests(log) == expected


def test_a_job_that_failed_after_its_tests_passed_is_shown_by_its_error_lines() -> None:
    log = [*RUNNER[:2], "supplemental-e2e-tests summary: 1/1 passed, 0 failed", "##[error]bad"]
    assert judge_run.failure_details(log) == [RUNNER[1], "##[error]bad"]
