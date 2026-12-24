from collections.abc import Callable
from typing import Any

import pytest

import job_logs
import judge_run

SHA = "a" * 40
DEFINITIONS = "assert-cpp-definition-is-used-in-src-report"
DEAD_ALIAS = "src/a.h:3:5: type alias p_t is reached from no root"
DEAD_MEMBER = "src/a.h:9:2: data member S::m is reached from no root"


@pytest.fixture(name="swept")
def fixture_swept(
    monkeypatch: pytest.MonkeyPatch, job: Callable[..., dict[str, Any]]
) -> Callable[[str, list[str]], judge_run.Watch]:
    def sweep(name: str, log: list[str]) -> judge_run.Watch:
        monkeypatch.setattr(judge_run, "jobs_of", lambda slug, run_id: [job(name, "failure", 3)])
        monkeypatch.setattr(judge_run, "job_log", lambda slug, job_id: log)
        watch = judge_run.Watch("owner/name", SHA, set, list)
        run = {"databaseId": 7, "workflowName": "deltahdl", "status": "completed"}
        watch.sweep([{**run, "conclusion": "failure"}])
        return watch

    return sweep


def test_the_judge_holds_a_definition_job_by_each_finding_its_log_reads(
    swept: Callable[[str, list[str]], judge_run.Watch],
) -> None:
    watch = swept(DEFINITIONS, [f"  Dead: {DEAD_ALIAS}", f"  Dead: {DEAD_MEMBER}"])
    assert [(failure.name, failure.excused) for failure in watch.ended.failures] == [
        ("p_t", False),
        ("S::m", False),
    ]


def test_the_judge_reads_a_gate_report_through_the_log_reader(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    said = "line 7 of delta::Count(int) is reached by no unit test"
    monkeypatch.setattr(judge_run, "job_log", lambda slug, job_id: [f"##[error]{said} [a.h]"])
    assert judge_run.gate_reports("owner/name", {"id": 5}) == (
        [job_logs.Report(said, "delta::Count(int)", 7, "a.h")],
        [],
    )
