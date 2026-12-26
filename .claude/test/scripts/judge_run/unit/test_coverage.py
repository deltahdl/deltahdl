from collections.abc import Callable
from typing import Any

import pytest

import job_logs
import judge_run

SHA = "a" * 40
UNIT, INTEGRATION, E2E = judge_run.TIERS
GAP_IN_COUNT = "##[error]line 7 of delta::Count(int) is reached by no unit test"
EXITED = "##[error]Process completed with exit code 1."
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
) -> Callable[..., judge_run.Push]:
    def push() -> judge_run.Push:
        monkeypatch.setattr(judge_run, "run", lambda arguments: DIFF)
        return judge_run.Push(SHA, "base")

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
        return [
            {
                "databaseId": number,
                "headSha": f"sha{number}",
                "conclusion": "cancelled" if "cancelled" in run.values() or not run else "failure",
            }
            for number, run in enumerate(runs)
        ]

    return serve


def test_the_lines_a_push_added_are_read_from_its_diff(
    diffed: Callable[..., judge_run.Push],
) -> None:
    assert diffed().added == {"src/a.cpp": {1, 2, 7}, "b.h": {3}}


def test_the_text_a_push_added_is_read_from_its_diff(
    diffed: Callable[..., judge_run.Push],
) -> None:
    assert diffed().text == {"src/a.cpp": ["new", "more", "seven"], "b.h": ["int Added(int a);"]}


@pytest.mark.parametrize(
    ("name", "path", "expected"),
    [
        ("Added", "b.h", True),
        ("Added", "src/a.cpp", False),
        ("Added", "src/other.cpp", False),
        ("seven", "src/a.cpp", False),
        ("Add", "b.h", False),
        ("gone", "gone.cpp", False),
    ],
)
def test_a_function_is_added_when_the_push_wrote_its_name_with_a_call_bracket_in_its_file(
    diffed: Callable[..., judge_run.Push], name: str, path: str, expected: bool
) -> None:
    assert diffed().adds_function(name, path) is expected


@pytest.mark.parametrize(
    ("function", "line", "path", "added"),
    [
        ("delta::Count(int)", 7, "src/a.cpp", True),
        ("delta::Count(int)", 7, "b.h", False),
        ("delta::(anonymous namespace)::Count(int)", 7, "src/other.cpp", False),
        ("Added(int)", 3, "b.h", True),
        ("Added(int)", None, "b.h", True),
        ("Added(int)", None, "src/a.cpp", False),
        ("Count(int)", None, "b.h", False),
    ],
)
def test_a_gap_is_charged_to_the_push_when_it_is_on_what_the_push_added_to_its_file(
    diffed: Callable[..., judge_run.Push], function: str, line: int | None, path: str, added: bool
) -> None:
    report = job_logs.Report("a gap", function, line, path)
    charged = job_logs.Gap("gate", "a gap", function, path, line, SHA, SHA)
    assert judge_run.new_gaps(diffed(), "gate", [report]) == ([charged] if added else [])


def test_a_gap_the_gate_names_no_file_of_raises(diffed: Callable[..., judge_run.Push]) -> None:
    with pytest.raises(
        RuntimeError,
        match=f"^a coverage gate names no file in 'a gap', so whether {SHA} added what it reports",
    ):
        judge_run.new_gaps(diffed(), "gate", [job_logs.Report("a gap", "Added(int)", 3)])


@pytest.mark.parametrize(("runs", "expected"), [
    ([{"a": "failure"}] * 5, {"a"}),
    ([{"a": "failure"}] * 4, set()),
    ([{"a": "failure"}] * 4 + [{"a": "success"}], set()),
    ([{"a": "failure"}] * 4 + [{"a": "skipped"}], {"a"}),
    ([{"a": "skipped"}] * 5, set()),
    ([{"a": "timed_out", "b": "failure"}] * 4 + [{"a": "startup_failure", "b": "success"}], {"a"}),
    ([{"a": "failure"}] * 5 + [{"a": "success"}], {"a"}),
    ([{"a": "success"}] * 5, set()),
    ([{"a-report": "failure"}] * 4 + [{"a": "success", "a-report": "skipped"}], set()),
    ([{"a-report": "failure"}] * 4 + [{"a": "failure", "a-report": "skipped"}], {"a-report"}),
    ([{"a": "failure"}] * 4 + [{"a": "skipped", "a-report": "success"}], set()),
    ([{"a": "failure"}] * 4 + [{"a": "skipped", "a-shard-1": "failure"}], {"a"}),
    ([{"a": "failure", "b": "cancelled"}] * 5, set()),
    ([{"b": "cancelled"}, {}] + [{"a": "failure"}] * 5, {"a"}),
    ([{"b": "cancelled"}, {}] + [{"a": "failure"}] * 4, set()),
    ([{"a": "cancelled", "b": "failure"}] + [{"a": "failure"}] * 5, {"a"}),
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
    ([{}, {"another": "skipped"}], "sha1"),
    ([{UNIT: "failure", "another": "cancelled"}, {UNIT: "failure"}], "sha0"),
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
