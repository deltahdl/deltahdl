from collections.abc import Callable
from typing import Any

import pytest

import job_logs
import judge_run

SHA = "a" * 40
UNIT, INTEGRATION, E2E = judge_run.TIERS
GAP_IN_COUNT = "##[error]line 7 of delta::Count(int) is reached by no unit test"
EXITED = "##[error]Process completed with exit code 1."
SOURCE = """namespace delta {
struct Box {
  int side = 1;

  int Size() const {
    return side;
  }
  int spare = 0;
};

int Count(int a) {
  if (a > 0) return a;

  return -a;
}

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
    ("number", "signature", "expected"),
    [
        (14, "delta::Count(int)", "a.cpp"),
        (14, "Count(int)", "a.cpp"),
        (14, "delta::Recount(int)", None),
        (14, "delta::Box::Size() const", None),
        (6, "delta::Box::Size() const", "a.cpp"),
        (8, "delta::Box::Size() const", None),
        (17, "delta::Recount(int)", None),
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
    report = job_logs.Report("a gap", function, line)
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


@pytest.mark.parametrize(("runs", "expected"), [
    ([{UNIT: "failure"}, {UNIT: "success"}], ["delta::Count(int)"]),
    ([{UNIT: "success"}, {UNIT: "failure"}], []),
    ([{UNIT: "skipped"}, {E2E: "failure"}, {UNIT: "failure"}], ["delta::Count(int)"]),
    ([{UNIT: "cancelled", E2E: "failure"}, {UNIT: "timed_out"}], ["delta::Count(int)"]),
])
def test_what_a_gate_reports_is_read_from_the_last_run_that_measured_it(
    history: Callable[..., list[dict[str, Any]]], runs: list[dict[str, Any]], expected: list[str]
) -> None:
    watch = judge_run.Watch("owner/name", SHA, set, list)
    reports = judge_run.last_reports("owner/name", UNIT, watch, history(*runs))
    assert [report.function for report in reports] == expected


def test_a_run_whose_gate_measured_nothing_is_passed_over_for_what_it_reports(
    history: Callable[..., list[dict[str, Any]]],
) -> None:
    runs = history({E2E: "failure"}, {UNIT: "failure"}, {E2E: "success"}, logs={E2E: EXITED})
    watch = judge_run.Watch("owner/name", SHA, set, list)
    assert not judge_run.last_reports("owner/name", E2E, watch, runs)


def test_a_gate_no_run_measured_is_said_to_be_missing(
    history: Callable[..., list[dict[str, Any]]], capsys: pytest.CaptureFixture[str]
) -> None:
    watch = judge_run.Watch("owner/name", SHA, set, list)
    reports = judge_run.last_reports("owner/name", UNIT, watch, history({UNIT: "skipped"}))
    assert (reports, capsys.readouterr().out) == ([], (
        f"NOT MEASURED: no finished run of deltahdl on main shows what {UNIT} reports, so any gap"
        " it has is missing from the failures listed.\n"
    ))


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
