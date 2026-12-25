import json
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import red_runs
import watch_push

SHA = "a" * 40
STARTED = [{"databaseId": 7}]
GATE = red_runs.EXCEPTED[0]


def seen(status: str, conclusion: str, jobs: dict[str, str]) -> dict[str, Any]:
    return {
        "status": status,
        "conclusion": conclusion,
        "jobs": [
            {"name": name, "conclusion": ended, "steps": []} for name, ended in jobs.items()
        ],
    }


def stopped(steps: dict[str, str]) -> dict[str, Any]:
    listed = [{"name": name, "conclusion": told} for name, told in steps.items()]
    job = {"name": "build", "conclusion": "cancelled", "steps": listed}
    return {"status": "completed", "conclusion": "cancelled", "jobs": [job]}


@pytest.fixture(name="watch")
def fixture_watch(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> Callable[..., str]:
    def run(*answers: Any, lasting: float = 60) -> str:
        left = iter(answers)
        monkeypatch.setattr(watch_push, "gh", lambda *_: next(left))
        monkeypatch.setattr(time, "sleep", lambda _: None)
        note, ends = tmp_path / "some.yml.red", time.monotonic() + lasting
        return watch_push.failed(Path(), "some.yml", SHA, note, ends) or ""

    return run


@pytest.mark.parametrize(
    "answers",
    [
        [STARTED, seen("completed", "success", {"lint": "success", "later": "skipped"})],
        [[], STARTED, seen("completed", "success", {"lint": "success"})],
        [
            STARTED,
            seen("in_progress", "", {GATE: "failure", "lint": ""}),
            seen("completed", "failure", {GATE: "failure", "lint": "success"}),
        ],
        [STARTED, seen("completed", "cancelled", {"lint": "success", "build": "cancelled"})],
        [STARTED, seen("completed", "cancelled", {})],
    ],
)
def test_a_run_that_fails_in_no_job_but_a_coverage_gate_wakes_no_one(
    watch: Callable[..., str], answers: list[Any]
) -> None:
    assert watch(*answers) == ""


def test_a_failed_job_is_told_while_the_rest_of_its_run_goes_on(
    watch: Callable[..., str]
) -> None:
    said = watch(
        STARTED,
        seen("in_progress", "", {"lint": "", "build": ""}),
        seen("in_progress", "", {"lint": "failure", "build": "", GATE: "failure"}),
    )
    assert [line for line in said.splitlines() if line.startswith("  ")] == ["  lint: failure"]


def test_the_jobs_that_failed_are_noted_and_those_cancelled_are_not(
    watch: Callable[..., str], tmp_path: Path
) -> None:
    watch(STARTED, seen("in_progress", "", {"lint": "failure", "a / b": "cancelled", GATE: ""}))
    held = {path.name: json.loads(path.read_text()) for path in tmp_path.iterdir()}
    assert held == {"some.yml.red": {"sha": SHA, "names": ["lint"]}}


@pytest.mark.parametrize(
    ("steps", "told"),
    [
        ({"Compile": "failure", watch_push.CANCELS: "success"}, True),
        ({"Compile": "failure", watch_push.CANCELS: "cancelled"}, True),
        ({"Compile": "failure", watch_push.CANCELS: "skipped"}, False),
        ({"Compile": "failure", watch_push.CANCELS: ""}, False),
        ({"Compile": "cancelled", watch_push.CANCELS: "cancelled"}, False),
        ({"Compile": "failure"}, False),
    ],
)
def test_a_job_that_failed_and_cancelled_its_run_is_told_as_failed(
    watch: Callable[..., str], steps: dict[str, str], told: bool
) -> None:
    assert ("  build: failure" in watch(STARTED, stopped(steps)).splitlines()) is told


def test_a_long_list_of_failed_jobs_is_cut_and_counted(watch: Callable[..., str]) -> None:
    jobs = {f"job-{number}": "failure" for number in range(watch_push.SHOWN_JOBS + 3)}
    said = watch(STARTED, seen("completed", "failure", jobs))
    assert [line for line in said.splitlines() if line.startswith("  ")][-2:] == [
        "  job-11: failure", "  and 3 more"
    ]


def test_a_run_that_fails_before_any_job_is_told(watch: Callable[..., str]) -> None:
    said = watch(STARTED, seen("completed", "startup_failure", {}))
    assert "ended as startup_failure and lists no failed job" in said


def test_a_workflow_the_push_does_not_start_wakes_no_one(
    watch: Callable[..., str], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(watch_push, "START_SECONDS", 0)
    assert watch([]) == ""


def test_a_run_that_never_ends_is_told(watch: Callable[..., str]) -> None:
    assert "nothing watches it any longer" in watch(STARTED, lasting=0)
