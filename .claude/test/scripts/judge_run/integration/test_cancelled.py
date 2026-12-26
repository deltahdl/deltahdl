import json
from collections.abc import Callable, Sequence
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

Jobs = dict[str, str]
Runner = Callable[..., SimpleNamespace]
Maker = Callable[..., dict[str, Any]]

TESTS = "run-unit-tests-for-coverage"
LATE = "The job has exceeded the maximum execution time of 30m0s"
HAND = "The run was canceled by @someone."
NEWER = "Canceling since a higher priority waiting request for deltahdl-main exists"
WATCHED = {"deltahdl": "src/a.cpp", "markdownlint": "a.md"}


@pytest.fixture(name="served")
def fixture_served(github: Callable[..., None], job: Maker, ci_run: Maker) -> Callable[..., None]:
    def serve(runs: dict[str, Jobs], notes: Sequence[str] = ()) -> None:
        listed: list[dict[str, Any]] = []
        jobs: dict[int, list[dict[str, Any]]] = {}
        for number, (name, told) in enumerate(runs.items(), 7):
            seen = [ending for ending in ("cancelled", "failure") if ending in told.values()]
            listed.append(ci_run(number, seen[0] if seen else "success", name))
            jobs[number] = [
                job(title, ending, 10 * number + place)
                for place, (title, ending) in enumerate(told.items())
            ]
        every = [entry["id"] for entries in jobs.values() for entry in entries]
        github([listed], jobs, {number: [] for number in every}, notes=dict.fromkeys(every, notes))

    return serve


@pytest.fixture(name="ended")
def fixture_ended(
    judge: Runner,
    served: Callable[..., None],
    push: Callable[[dict[str, str]], str],
    pushed: str,
) -> Runner:
    served({"deltahdl": {TESTS: "success"}})
    judge(pushed)

    def run(
        runs: dict[str, Jobs], later: Sequence[str] = (), notes: Sequence[str] = ()
    ) -> SimpleNamespace:
        sha = push({WATCHED[name]: "One.\n" for name in runs})
        for number, name in enumerate(later):
            push({WATCHED[name]: f"One and {number}.\n"})
        served(runs, notes)
        result = judge(sha)
        result.sha, result.held = sha, json.loads(Path(".git/judge_run.json").read_text())
        return result

    return run


@pytest.mark.parametrize("note", [NEWER, HAND, LATE])
@pytest.mark.parametrize(
    ("runs", "verdict"),
    [
        (
            {"deltahdl": {"build": "cancelled"}},
            "VERDICT: SUPERSEDED (runs 7): a newer push started deltahdl again; judge that push's"
            " runs.",
        ),
        (
            {"deltahdl": {"build": "cancelled"}, "markdownlint": {"lint": "cancelled"}},
            "VERDICT: SUPERSEDED (runs 7, 8): a newer push started deltahdl, markdownlint again;"
            " judge that push's runs.",
        ),
    ],
)
def test_a_run_whose_workflow_a_newer_push_started_again_is_superseded(
    ended: Runner, pushed: str, runs: dict[str, Jobs], verdict: str, note: str
) -> None:
    result = ended(runs, ["markdownlint", "deltahdl"], [note])
    assert (result.code, result.verdict, result.held["sha"]) == (3, [verdict], pushed)


def test_a_job_that_ran_out_of_time_stops_a_push_when_no_newer_push_runs_it_again(
    ended: Runner,
) -> None:
    result = ended({"deltahdl": {"build": "cancelled", TESTS: "skipped"}}, notes=[LATE])
    assert (result.code, result.verdict, [stop["name"] for stop in result.held["stops"]]) == (
        1, ["VERDICT: RED (runs 7)"], ["build"]
    )


def test_a_run_cancelled_by_hand_closes_no_issue(ended: Runner, pushed: str) -> None:
    result = ended({"deltahdl": {"build": "cancelled"}}, notes=[HAND])
    assert (result.code, result.out[-2:], result.held["sha"]) == (
        6,
        [
            "VERDICT: CANCELLED (runs 7): Run 7 of deltahdl was cancelled and no newer push started"
            f" it again (GitHub notes {HAND!r}).",
            "Next: close no issue on this push; each stays open until a run that ends by itself is"
            " judged. Where a note names a person, tell the user and leave it to them to start the"
            " run again; otherwise start it again with gh run rerun and its number. Then judge"
            f" {result.sha} again.",
        ],
        pushed,
    )


@pytest.mark.parametrize(("note", "verdict"), [(HAND, "CANCELLED"), (LATE, "RED")])
def test_a_newer_push_that_started_another_workflow_took_no_place(
    ended: Runner, note: str, verdict: str
) -> None:
    result = ended({"deltahdl": {"build": "cancelled"}}, ["markdownlint"], [note])
    assert result.verdict[0].startswith(f"VERDICT: {verdict} (runs 7)")


@pytest.mark.parametrize(
    ("runs", "again", "verdict"),
    [
        (
            {"deltahdl": {TESTS: "success"}, "markdownlint": {"lint": "cancelled"}},
            "markdownlint",
            "VERDICT: CLEAN (runs 7; judged with the newer push: markdownlint)",
        ),
        (
            {"deltahdl": {TESTS: "failure"}, "markdownlint": {"lint": "cancelled"}},
            "markdownlint",
            "VERDICT: RED (runs 7; judged with the newer push: markdownlint)",
        ),
        (
            {"deltahdl": {TESTS: "cancelled"}, "markdownlint": {"lint": "success"}},
            "deltahdl",
            "VERDICT: CLEAN (runs 8; judged with the newer push: deltahdl)",
        ),
    ],
)
def test_the_runs_a_newer_push_did_not_start_again_are_judged(
    ended: Runner, runs: dict[str, Jobs], again: str, verdict: str
) -> None:
    result = ended(runs, [again], [NEWER])
    assert (result.verdict, result.held["sha"]) == ([verdict], result.sha)


@pytest.fixture(name="served_twice")
def fixture_served_twice(
    github: Callable[..., None], job: Maker, ci_run: Maker
) -> Callable[[Sequence[int]], None]:
    def serve(numbers: Sequence[int]) -> None:
        endings = {7: "cancelled", 8: "success"}
        github(
            [[ci_run(number, endings[number]) for number in numbers]],
            {number: [job("build", ending, number)] for number, ending in endings.items()},
        )

    return serve


@pytest.mark.parametrize("numbers", [(8, 7), (7, 8)])
def test_a_run_whose_place_a_newer_one_of_the_same_commit_took_is_left_out(
    judge: Runner,
    served_twice: Callable[[Sequence[int]], None],
    pushed: str,
    numbers: tuple[int, int],
) -> None:
    served_twice(numbers)
    assert judge(pushed).verdict == ["VERDICT: CLEAN (runs 8)"]


def test_a_failure_left_to_a_newer_push_hides_no_run_cancelled_by_hand(
    judge: Runner,
    served: Callable[..., None],
    push: Callable[[dict[str, str]], str],
    ended: Runner,
) -> None:
    ended({"deltahdl": {TESTS: "success"}, "markdownlint": {"lint": "success"}})
    older = push(dict.fromkeys(WATCHED.values(), "Two.\n"))
    newest = push({WATCHED["markdownlint"]: "Three.\n"})
    served({"markdownlint": {"lint": "success"}})
    judge(newest)
    served({"deltahdl": {"build": "cancelled"}, "markdownlint": {"lint": "failure"}}, [HAND])
    assert judge(older).verdict[0].startswith("VERDICT: CANCELLED (runs 7)")
