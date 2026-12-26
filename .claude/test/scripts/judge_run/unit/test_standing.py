from collections.abc import Callable, Iterable
from typing import Any

import pytest

import job_logs
import judge_run

SHA, FIRST = "a" * 40, "b" * 40
UNIT = judge_run.TIERS[0]
TITLES = ("deltahdl", "claude_hooks")
SHARDS = "lint-shard-${{ matrix.shard }}"


def failure(
    job: str, workflow: str = "deltahdl", name: str = "", excused: bool = False
) -> job_logs.Failure:
    return job_logs.Failure(workflow, job, name or job, "it failed", FIRST, excused)


@pytest.fixture(name="left")
def fixture_left(
    monkeypatch: pytest.MonkeyPatch, job: Callable[..., dict[str, Any]]
) -> Callable[..., list[str]]:
    def ask(
        *charged: job_logs.Failure,
        jobs: Iterable[tuple[str, str]] = (),
        log: Iterable[str] = (),
        judged: Iterable[str] = (),
        ending: str | None = "success",
    ) -> list[str]:
        run = {
            "databaseId": 7,
            "workflowName": "deltahdl",
            "status": "completed" if ending else "in_progress",
            "conclusion": ending,
        }
        listed = [job(*told, number) for number, told in enumerate(jobs)]
        monkeypatch.setattr(judge_run, "jobs_of", lambda slug, run_id: listed)
        monkeypatch.setattr(judge_run, "job_log", lambda slug, job_id: list(log))
        watch = judge_run.Watch("owner/name", SHA, lambda: {"old"}, list)
        watch.sweep([run])
        runs = [run] if ending else []
        return [
            kept.name for kept in judge_run.still_failing(charged, watch, judged, TITLES, runs)
        ]

    return ask


@pytest.mark.parametrize(
    ("ending", "whole", "expected"),
    [
        ("success", "failure", []),
        ("failure", "failure", []),
        ("cancelled", "failure", []),
        ("cancelled", "cancelled", ["build"]),
        ("skipped", "failure", ["build"]),
        ("neutral", "failure", ["build"]),
    ],
)
def test_a_failed_job_is_held_until_it_passes_or_is_reported_afresh(
    left: Callable[..., list[str]], ending: str, whole: str, expected: list[str]
) -> None:
    assert left(failure("build"), jobs=[("build", ending)], ending=whole) == expected


def test_every_test_that_failed_in_a_job_is_held_with_it(left: Callable[..., list[str]]) -> None:
    charged = [failure("unit-test-1", name=name) for name in ("A.Fails", "B.Fails")]
    assert left(*charged, jobs=[("unit-test-1", "skipped")]) == ["A.Fails", "B.Fails"]


def test_a_job_of_the_same_name_in_another_workflow_settles_nothing(
    left: Callable[..., list[str]],
) -> None:
    assert left(failure("pylint", "claude_hooks"), jobs=[("pylint", "success")]) == ["pylint"]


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
    ],
)
def test_a_skipped_matrix_job_stands_for_each_job_it_would_have_been(
    listed: str, job: str, expected: bool
) -> None:
    assert job_logs.may_stand_for(listed, job) is expected


def test_a_job_of_a_matrix_that_was_skipped_whole_is_held(left: Callable[..., list[str]]) -> None:
    assert left(failure("test-lrm"), jobs=[("test-${{ matrix.script }}", "skipped")]) == [
        "test-lrm"
    ]


@pytest.mark.parametrize(
    ("charged", "ending", "said"),
    [
        (failure("old"), "success", "because deltahdl has no job old any more."),
        (failure("old"), "failure", "because deltahdl has no job old any more."),
        (failure("a", "gone"), "success", "because no workflow is named gone any more."),
        (failure("a", "gone"), None, "because no workflow is named gone any more."),
    ],
)
def test_a_job_that_is_no_more_is_dropped_and_the_output_says_so(
    left: Callable[..., list[str]],
    capsys: pytest.CaptureFixture[str],
    charged: job_logs.Failure,
    ending: str | None,
    said: str,
) -> None:
    kept = left(charged, jobs=[("build", ending or "success")], ending=ending)
    assert (kept, capsys.readouterr().out.splitlines()[-1]) == (
        [], f"DROPPED: {charged.name}, charged to {FIRST}, {said}"
    )


@pytest.mark.parametrize(
    ("charged", "jobs", "expected"),
    [
        ("lint-shard-07", {"lint": "success", SHARDS: "skipped"}, []),
        ("lint-scan-shard-07", {"lint": "success", "lint-scan-shard-${{ m.s }}": "skipped"}, []),
        ("lint-report", {"lint": "success", "lint-report": "skipped"}, []),
        ("lint-shard-07", {"lint": "failure", SHARDS: "skipped"}, ["lint-shard-07"]),
        ("lint-shard-07", {SHARDS: "skipped"}, ["lint-shard-07"]),
        ("lint-tests", {"lint": "success", "lint-tests": "skipped"}, ["lint-tests"]),
        ("lint", {"lint": "skipped", "lint-shard-1": "success", "lint-report": "success"}, []),
        ("lint", {"lint": "skipped", "lint-scan-shard-1": "success"}, []),
        ("lint", {"lint": "skipped", "lint-shard-1": "failure", "lint-report": "success"},
         ["lint"]),
        ("lint", {"lint": "skipped", SHARDS: "skipped", "lint-report": "skipped"}, ["lint"]),
        ("lint", {"lint": "skipped", "lint-tests-shard-1": "success"}, ["lint"]),
    ],
)
def test_a_skipped_job_is_dropped_once_what_ran_in_its_place_passes(
    left: Callable[..., list[str]], charged: str, jobs: dict[str, str], expected: list[str]
) -> None:
    assert left(failure(charged), jobs=jobs.items(), ending="failure") == expected


@pytest.mark.parametrize("ending", ["cancelled", None])
def test_a_skipped_job_is_held_while_its_shards_may_still_run(
    left: Callable[..., list[str]], ending: str | None
) -> None:
    jobs = [("lint", "skipped"), ("lint-shard-1", "success")]
    assert left(failure("lint"), jobs=jobs, ending=ending) == ["lint"]


@pytest.mark.parametrize(
    ("charged", "jobs", "said"),
    [
        ("lint-shard-07", {"lint": "success", SHARDS: "skipped"}, "lint"),
        ("lint", {"lint": "skipped", "lint-shard-1": "success"}, "the jobs it was split into"),
    ],
)
def test_the_output_says_what_did_the_work_of_a_dropped_job(
    left: Callable[..., list[str]],
    capsys: pytest.CaptureFixture[str],
    charged: str,
    jobs: dict[str, str],
    said: str,
) -> None:
    left(failure(charged), jobs=jobs.items())
    assert capsys.readouterr().out.splitlines()[-1] == (
        f"DROPPED: {charged}, charged to {FIRST}, because all of its work was done by {said} and"
        " passed."
    )


@pytest.mark.parametrize(
    ("build", "ending"), [("success", "cancelled"), ("failure", "cancelled"), ("success", None)]
)
def test_a_run_that_did_not_end_shows_no_job_to_be_gone(
    left: Callable[..., list[str]], build: str, ending: str | None
) -> None:
    assert left(failure("old"), jobs=[("build", build)], ending=ending) == ["old"]


@pytest.mark.parametrize(("judged", "expected"), [([UNIT], []), ([], [UNIT])])
def test_what_a_gate_failed_of_its_own_is_held_until_the_gate_is_judged_again(
    left: Callable[..., list[str]], judged: list[str], expected: list[str]
) -> None:
    assert left(failure(UNIT), jobs=[(UNIT, "failure")], judged=judged) == expected


@pytest.mark.parametrize(
    ("workflow", "said", "expected"),
    [
        ("deltahdl", "passed", []),
        ("deltahdl", "untested", ["test-run-sv-tests"]),
        ("claude_hooks", "passed", ["test-run-sv-tests"]),
    ],
)
def test_a_script_test_skipped_because_the_same_files_passed_is_settled(
    left: Callable[..., list[str]], workflow: str, said: str, expected: list[str]
) -> None:
    jobs = [(judge_run.SCRIPT_DECIDER, "success"), ("test-run-sv-tests", "skipped")]
    kept = left(
        failure("test-run-sv-tests", workflow), jobs=jobs, log=[f"run-sv-tests={said}"]
    )
    assert kept == expected


@pytest.mark.parametrize(
    ("jobs", "ending", "expected"),
    [
        ([("build", "success")], "success", []),
        ([("build", "failure")], "failure", []),
        ([("build", "cancelled")], "cancelled", ["deltahdl.yml"]),
        ([("build", "success")], None, ["deltahdl.yml"]),
    ],
)
def test_a_run_that_failed_without_a_failed_job_is_held_until_one_says_more(
    left: Callable[..., list[str]],
    jobs: list[tuple[str, str]],
    ending: str | None,
    expected: list[str],
) -> None:
    assert left(failure("", name="deltahdl.yml"), jobs=jobs, ending=ending) == expected


@pytest.mark.parametrize(
    ("charged", "expected"),
    [
        (failure("old", excused=True), []),
        (failure("old"), ["old"]),
    ],
)
def test_a_job_failing_again_while_excused_replaces_only_what_was_excused_before(
    left: Callable[..., list[str]], charged: job_logs.Failure, expected: list[str]
) -> None:
    assert left(charged, jobs=[("old", "failure")], ending="failure") == expected


@pytest.mark.parametrize(
    ("title", "kept"),
    [("claude_hooks", (["build"], [UNIT], ["run-unit-tests"])), ("deltahdl", ([], [], []))],
)
def test_what_a_later_push_ran_again_is_forgotten(
    monkeypatch: pytest.MonkeyPatch,
    job: Callable[..., dict[str, Any]],
    title: str,
    kept: tuple[list[str], list[str], list[str]],
) -> None:
    listed = [job("build", "failure", 1), job(UNIT, "failure", 2), job("run-unit-tests")]
    monkeypatch.setattr(judge_run, "jobs_of", lambda slug, run_id: listed)
    monkeypatch.setattr(judge_run, "job_log", lambda slug, job_id: [])
    watch = judge_run.Watch("owner/name", SHA, set, list)
    watch.sweep([{"databaseId": 7, "workflowName": "deltahdl", "status": "completed",
                  "conclusion": "failure"}])
    watch.forget({title})
    assert (
        [failure.name for failure in watch.ended.failures],
        [held["name"] for held in watch.ended.coverage],
        list(watch.tests()),
    ) == kept
