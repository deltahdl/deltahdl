from collections.abc import Callable, Iterable
from typing import Any

import pytest

import judge_run

SHA = "a" * 40
TEST = "run-unit-tests-for-coverage"
LATE = "The job has exceeded the maximum execution time of 30m0s"
HAND = "The run was canceled by @someone."
STOPPED = "The operation was canceled."
Told = tuple[str, str, list[str]]


@pytest.fixture(name="noted")
def fixture_noted(
    monkeypatch: pytest.MonkeyPatch,
    job: Callable[..., dict[str, Any]],
    ci_run: Callable[..., dict[str, Any]],
) -> Callable[..., judge_run.Watch]:
    def note(
        *jobs: Told, again: Iterable[str] = (), ending: str = "cancelled"
    ) -> judge_run.Watch:
        listed = [job(name, told, number) for number, (name, told, _) in enumerate(jobs)]
        started = {(SHA, "the newest push"): set(again)}
        run = ci_run(conclusion=ending)
        for name in ("jobs_of", "finished_jobs"):
            monkeypatch.setattr(judge_run, name, lambda slug, run_id: listed)
        monkeypatch.setattr(judge_run, "job_log", lambda slug, job_id: [])
        monkeypatch.setattr(judge_run, "notes_on", lambda slug, job_id: jobs[job_id][2])
        monkeypatch.setattr(judge_run, "pushes", lambda: ["the newest push", SHA])
        monkeypatch.setattr(judge_run, "started_since", lambda sha, newest: started[sha, newest])
        watch = judge_run.Watch("owner/name", SHA, set, list)
        watch.sweep([run])
        watch.note_cancelled([run])
        return watch

    return note


@pytest.mark.parametrize(
    ("again", "expected"),
    [
        (["deltahdl"], (["deltahdl"], 0)),
        (["claude_hooks", "deltahdl"], (["deltahdl"], 0)),
        (["claude_hooks"], ([], 1)),
        ([], ([], 1)),
    ],
)
def test_a_cancelled_run_is_left_only_to_a_newer_push_that_started_its_workflow_again(
    noted: Callable[..., judge_run.Watch], again: list[str], expected: tuple[list[str], int]
) -> None:
    ended = noted(("build", "cancelled", [STOPPED]), again=again).ended
    assert (ended.replaced, len(ended.cancelled)) == expected


@pytest.mark.parametrize(
    ("jobs", "failed", "cancelled"),
    [
        ([("build", "cancelled", [LATE, STOPPED])], ["build"], 0),
        ([("build", "cancelled", ["a warning", LATE])], ["build"], 0),
        ([("build", "cancelled", [LATE]), ("lint", "cancelled", [LATE])], ["build", "lint"], 0),
        ([("build", "failure", []), ("lint", "cancelled", [LATE])], ["build", "lint"], 0),
        ([("build", "cancelled", [LATE]), ("lint", "cancelled", [HAND])], ["build"], 1),
        ([("build", "failure", []), ("lint", "cancelled", [HAND])], ["build"], 1),
        ([("build", "cancelled", [HAND, STOPPED])], [], 1),
        ([("build", "cancelled", [])], [], 1),
        ([("build", "success", [LATE])], [], 1),
        ([], [], 1),
    ],
)
def test_a_cancelled_job_counts_as_failed_only_when_github_notes_that_it_ran_out_of_time(
    noted: Callable[..., judge_run.Watch], jobs: list[Told], failed: list[str], cancelled: int
) -> None:
    ended = noted(*jobs).ended
    assert (ended.jobs(excused=False), len(ended.cancelled)) == (failed, cancelled)


@pytest.mark.parametrize(
    ("notes", "told"),
    [
        ([[HAND, STOPPED], [HAND]], f"{HAND!r}, {STOPPED!r}"),
        ([[HAND], [LATE]], repr(HAND)),
        ([[], []], "nothing"),
        ([], "nothing"),
    ],
)
def test_a_run_nobody_started_again_is_told_with_what_github_notes_on_its_jobs(
    noted: Callable[..., judge_run.Watch], notes: list[list[str]], told: str
) -> None:
    jobs = [(f"job-{number}", "cancelled", said) for number, said in enumerate(notes)]
    assert noted(*jobs).ended.cancelled == [
        "Run 7 of deltahdl was cancelled and no newer push started it again (GitHub notes"
        f" {told})."
    ]


def test_a_job_out_of_time_is_told_like_any_other_that_failed(
    noted: Callable[..., judge_run.Watch], capsys: pytest.CaptureFixture[str]
) -> None:
    noted(("build", "cancelled", [LATE]))
    assert capsys.readouterr().out.splitlines() == [
        "build ran out of time, as GitHub notes on it, so it counts as failed.",
        "FAILED: build (job 0, run 7)",
    ]


@pytest.mark.parametrize(
    ("ending", "jobs", "expected"),
    [
        ("cancelled", [(TEST, "skipped", []), ("build", "cancelled", [STOPPED])], []),
        ("success", [(TEST, "skipped", [])], [TEST]),
    ],
)
def test_only_the_tests_of_a_cancelled_run_are_left_to_a_newer_push(
    noted: Callable[..., judge_run.Watch], ending: str, jobs: list[Told], expected: list[str]
) -> None:
    assert noted(*jobs, again=["deltahdl"], ending=ending).unpassed_tests() == expected


def test_of_a_cancelled_run_its_jobs_alone_are_missed(
    noted: Callable[..., judge_run.Watch],
) -> None:
    jobs: list[Told] = [(TEST, "skipped", []), ("build", "cancelled", [STOPPED])]
    assert noted(*jobs).unpassed_tests() == ["build", TEST]


def test_what_a_run_showed_before_a_newer_push_stopped_it_still_counts(
    noted: Callable[..., judge_run.Watch],
) -> None:
    jobs: list[Told] = [("lint", "failure", []), ("build", "success", []), (TEST, "cancelled", [])]
    watch = noted(*jobs, again=["deltahdl"])
    assert (watch.ended.jobs(excused=False), watch.endings["deltahdl", "build"]) == (
        ["lint"], "success"
    )


def test_a_job_out_of_time_in_a_run_that_went_on_is_charged_once(
    noted: Callable[..., judge_run.Watch],
) -> None:
    ended = noted(("build", "cancelled", [LATE]), ending="failure").ended
    assert (len(ended.failures), ended.cancelled) == (1, [])
