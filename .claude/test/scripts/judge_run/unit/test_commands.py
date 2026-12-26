import json
import re
import subprocess
import time
from collections.abc import Callable
from types import SimpleNamespace
from typing import Any

import pytest

import judge_run

SHA = "a" * 40
OLDER = "b" * 40


def done(code: int = 0, out: str = "", err: str = "") -> subprocess.CompletedProcess[str]:
    return subprocess.CompletedProcess([], code, out, err)


@pytest.fixture(name="commands")
def fixture_commands(monkeypatch: pytest.MonkeyPatch) -> SimpleNamespace:
    seen = SimpleNamespace(calls=[], inputs=[], waits=[], answers=[])

    def answer(arguments: list[str], **options: Any) -> Any:
        seen.calls.append(arguments)
        seen.inputs.append(options.get("input"))
        return seen.answers.pop(0)

    monkeypatch.setattr(subprocess, "run", answer)
    monkeypatch.setattr(time, "sleep", seen.waits.append)
    return seen


@pytest.fixture(name="pages")
def fixture_pages(monkeypatch: pytest.MonkeyPatch) -> Callable[..., list[tuple[int, int]]]:

    def serve(
        jobs: list[dict[str, Any]], largest: int = 100, whole_before: int = 0
    ) -> list[tuple[int, int]]:
        asked: list[tuple[int, int]] = []

        def insist(arguments: list[str]) -> str | None:
            listing, failure = page(arguments)
            if failure:
                raise RuntimeError(failure)
            return listing

        def page(arguments: list[str]) -> tuple[str | None, str | None]:
            [(size, number)] = [
                (int(a), int(b)) for a, b in re.findall(r"per_page=(\d+)&page=(\d+)$", arguments[2])
            ]
            asked.append((size, number))
            if size > largest and len(asked) > whole_before:
                return None, "exit status 1: HTTP 502"
            return json.dumps(jobs[(number - 1) * size:number * size]), None

        monkeypatch.setattr(judge_run, "attempt", page)
        monkeypatch.setattr(judge_run, "run", insist)
        return asked

    return serve


@pytest.fixture(name="polled")
def fixture_polled(monkeypatch: pytest.MonkeyPatch) -> Callable[..., list[float]]:
    def serve(*answers: list[str]) -> list[float]:
        waits: list[float] = []
        left = [[{"workflowName": name} for name in names] for names in answers]
        monkeypatch.setattr(time, "sleep", waits.append)
        monkeypatch.setattr(
            judge_run, "runs_of", lambda sha: left.pop(0) if len(left) > 1 else left[0]
        )
        return waits

    return serve


def test_a_command_gives_what_it_printed(commands: SimpleNamespace) -> None:
    commands.answers = [done(out="a")]
    assert judge_run.run(["git", "log"]) == "a"


def test_a_command_is_handed_its_input(commands: SimpleNamespace) -> None:
    commands.answers = [done()]
    judge_run.run(["curl"], stdin="a header")
    assert commands.inputs == ["a header"]


@pytest.mark.parametrize(("failures", "waits"), [(1, [15]), (2, [15, 30]), (3, [15, 30, 60])])
def test_a_failing_command_is_tried_again_after_longer_and_longer_waits(
    commands: SimpleNamespace, failures: int, waits: list[int]
) -> None:
    commands.answers = [done(1)] * failures + [done(out="a")]
    assert (judge_run.run(["gh"]), commands.waits) == ("a", waits)


@pytest.fixture(name="given_up")
def fixture_given_up(commands: SimpleNamespace) -> SimpleNamespace:
    commands.answers = [done(1)] * 4
    with pytest.raises(RuntimeError):
        judge_run.run(["gh"])
    return commands


def test_nothing_is_waited_for_after_the_last_try(given_up: SimpleNamespace) -> None:
    assert given_up.waits == [15, 30, 60]


def test_a_command_that_keeps_failing_raises_with_its_last_error(commands: SimpleNamespace) -> None:
    commands.answers = [done(1, err="first")] * 3 + [done(4, err=" last \n")]
    with pytest.raises(
        RuntimeError, match=r"^gh api a b failed 4 times, the last with exit status 4: last$"
    ):
        judge_run.run(["gh", "api", "a", "b", "c"])


def test_what_is_json_is_parsed() -> None:
    assert judge_run.parsed("[1]", "gh") == [1]


@pytest.mark.parametrize("text", ["", "HTTP 502"])
def test_what_is_not_json_raises(text: str) -> None:
    with pytest.raises(RuntimeError, match="^gh run list printed what is not JSON"):
        judge_run.parsed(text, "gh run list")


def test_an_empty_answer_from_github_raises(commands: SimpleNamespace) -> None:
    commands.answers = [done()]
    with pytest.raises(RuntimeError, match="^gh run list --branch printed what is not JSON"):
        judge_run.gh_json(["run", "list", "--branch", "main"])


@pytest.mark.parametrize(
    ("answer", "expected"),
    [
        (done(out="a"), ("a", None)),
        (done(1, out="a", err=" bad login\n"), (None, "exit status 1: bad login")),
    ],
)
def test_a_single_try_gives_the_output_or_the_error(
    commands: SimpleNamespace,
    answer: subprocess.CompletedProcess[str],
    expected: tuple[None, str] | tuple[str, None],
) -> None:
    commands.answers = [answer]
    assert judge_run.attempt(["gh"]) == expected


@pytest.mark.parametrize("count", [0, 1, 99, 100, 101, 250])
@pytest.mark.parametrize("largest", [100, 50, 25, 5, 1])
def test_every_job_of_a_run_is_listed_once(
    pages: Callable[..., list[tuple[int, int]]], count: int, largest: int
) -> None:
    jobs = [{"id": number} for number in range(count)]
    pages(jobs, largest)
    assert judge_run.jobs_of("owner/name", 7) == jobs


@pytest.mark.parametrize("ending", ["cancelled", "failure", "success", "skipped", None])
def test_a_job_is_listed_with_the_ending_github_gives_it(
    pages: Callable[..., list[tuple[int, int]]], ending: str | None
) -> None:
    listed = [{"id": 1, "name": "build", "status": "completed", "conclusion": ending}]
    pages(listed)
    assert judge_run.jobs_of("owner/name", 7) == listed


def test_the_jobs_of_a_run_are_asked_for_without_their_steps(commands: SimpleNamespace) -> None:
    commands.answers = [done(out="[]")]
    judge_run.jobs_of("owner/name", 7)
    assert commands.calls[0][-1] == "[.jobs[] | {id, name, status, conclusion}]"


def test_a_page_refused_partway_is_asked_for_again_in_smaller_ones(
    pages: Callable[..., list[tuple[int, int]]],
) -> None:
    jobs = [{"id": number} for number in range(130)]
    asked = pages(jobs, largest=25, whole_before=1)
    assert (
        (judge_run.jobs_of("owner/name", 7), asked)
        == (jobs, [(100, 1), (100, 2), (50, 3), (25, 5), (25, 6)])
    )


def test_a_refused_page_is_reported_with_its_error(
    pages: Callable[..., list[tuple[int, int]]], capsys: pytest.CaptureFixture[str]
) -> None:
    pages([], largest=50)
    judge_run.jobs_of("owner/name", 7)
    assert (
        capsys.readouterr().out
        == "GitHub refused a page of 100 jobs of run 7 (exit status 1: HTTP 502); asking for 50 at"
        " a time.\n"
    )


def test_an_empty_page_listing_raises(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(judge_run, "attempt", lambda arguments: ("", None))
    with pytest.raises(
        RuntimeError, match="^the page of 100 jobs of run 7 after 0 printed what is not JSON"
    ):
        judge_run.jobs_of("owner/name", 7)


def test_the_smallest_page_is_retried_until_it_raises(monkeypatch: pytest.MonkeyPatch) -> None:
    def fail(arguments: list[str]) -> str:
        raise RuntimeError("failed 4 times")

    monkeypatch.setattr(judge_run, "attempt", lambda arguments: (None, "exit status 1: HTTP 502"))
    monkeypatch.setattr(judge_run, "run", fail)
    with pytest.raises(RuntimeError, match="failed 4 times"):
        judge_run.jobs_of("owner/name", 7)


def test_a_log_is_read_without_its_time_stamps(commands: SimpleNamespace) -> None:
    commands.answers = [
        done(out="a-secret\n"),
        done(out="2026-12-15T04:57:35.2832221Z one Z two\nthree\n"),
    ]
    assert judge_run.job_log("owner/name", 5) == ["one Z two", "three"]


def test_a_log_is_fetched_so_that_an_http_error_fails(commands: SimpleNamespace) -> None:
    commands.answers = [done(out="a-secret\n"), done()]
    judge_run.job_log("owner/name", 5)
    assert commands.calls[1] == [
        "curl",
        "-sSfL",
        "-H",
        "@-",
        "https://api.github.com/repos/owner/name/actions/jobs/5/logs",
    ]


def test_the_token_goes_to_curl_on_its_input_alone(commands: SimpleNamespace) -> None:
    commands.answers = [done(out="a-secret\n"), done()]
    judge_run.job_log("owner/name", 5)
    assert commands.inputs[1] == "Authorization: Bearer a-secret\n"


def test_the_runs_of_a_commit_are_asked_for_by_its_sha(commands: SimpleNamespace) -> None:
    commands.answers = [done(out="[]")]
    judge_run.runs_of(SHA)
    assert commands.calls[0][:5] == ["gh", "run", "list", "--commit", SHA]


@pytest.mark.parametrize("listed", [(7, 8, 9), (9, 8, 7), (8, 9, 7)])
def test_only_the_newest_run_of_each_workflow_is_given_back(
    commands: SimpleNamespace, listed: tuple[int, ...]
) -> None:
    named = {7: "deltahdl", 8: "claude_hooks", 9: "deltahdl"}
    runs = [{"databaseId": number, "workflowName": named[number]} for number in listed]
    commands.answers = [done(out=json.dumps(runs))]
    assert sorted(entry["databaseId"] for entry in judge_run.runs_of(SHA)) == [8, 9]


def test_what_github_notes_on_a_job_is_asked_for_by_its_number(commands: SimpleNamespace) -> None:
    commands.answers = [done(out='[{"message": "one", "title": ""}, {"message": "two"}]')]
    assert (judge_run.notes_on("owner/name", 5), commands.calls) == (
        ["one", "two"],
        [["gh", "api", "repos/owner/name/check-runs/5/annotations?per_page=100"]],
    )


@pytest.mark.parametrize(("answers", "expected", "missing", "waited"), [
    ([["a"]], ["a"], [], 0),
    ([[], ["a"]], ["a"], [], 20),
    ([["a"], ["a", "b"]], ["a", "b"], [], 20),
    ([["a"]], [], [], 0),
    ([["a"]], ["a", "c", "b"], ["b", "c"], 300),
    ([[]], ["a"], ["a"], 300),
    ([[]], [], [], 300),
])
def test_the_runs_a_push_should_start_are_waited_for(
    polled: Callable[..., list[float]],
    answers: list[list[str]],
    expected: list[str],
    missing: list[str],
    waited: int,
) -> None:
    waits = polled(*answers)
    assert (judge_run.wait_for_runs(SHA, expected)[1], sum(waits)) == (missing, waited)


def test_the_runs_that_started_are_given_back(polled: Callable[..., list[float]]) -> None:
    polled([], ["a"])
    assert judge_run.wait_for_runs(SHA, ["a"])[0] == [{"workflowName": "a"}]


@pytest.mark.parametrize(("code", "expected"), [(0, True), (1, False)])
def test_git_says_whether_a_commit_is_an_ancestor(
    commands: SimpleNamespace, code: int, expected: bool
) -> None:
    commands.answers = [done(code)]
    assert judge_run.is_ancestor(OLDER, SHA) is expected


def test_a_commit_git_does_not_know_raises(commands: SimpleNamespace) -> None:
    commands.answers = [done(128, err="fatal: Not a valid commit name\n")]
    with pytest.raises(
        RuntimeError,
        match=(
            f"^git merge-base --is-ancestor {OLDER} {SHA} exited with status 128: fatal: Not a"
            " valid commit name$"
        ),
    ):
        judge_run.is_ancestor(OLDER, SHA)


def test_the_earlier_runs_are_the_finished_ones_of_deltahdl_on_main(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    asked: list[list[str]] = []

    def answer(arguments: list[str]) -> list[dict[str, Any]]:
        asked.append(arguments)
        return []

    monkeypatch.setattr(judge_run, "gh_json", answer)
    judge_run.earlier_runs(SHA)
    assert asked == [[
        "run",
        "list",
        "--branch",
        "main",
        "--workflow",
        "deltahdl",
        "--status",
        "completed",
        "--limit",
        "40",
        "--json",
        "databaseId,headSha,conclusion",
    ]]


@pytest.mark.parametrize(("entry", "kept"), [
    ({"headSha": OLDER, "conclusion": "success"}, True),
    ({"headSha": OLDER, "conclusion": "failure"}, True),
    ({"headSha": OLDER, "conclusion": "cancelled"}, True),
    ({"headSha": OLDER, "conclusion": "startup_failure"}, False),
    ({"headSha": SHA, "conclusion": "failure"}, False),
    ({"headSha": "c" * 40, "conclusion": "failure"}, False),
])
def test_an_earlier_run_is_a_finished_one_of_an_ancestor(
    monkeypatch: pytest.MonkeyPatch, entry: dict[str, Any], kept: bool
) -> None:
    monkeypatch.setattr(judge_run, "gh_json", lambda arguments: [entry])
    monkeypatch.setattr(
        judge_run, "is_ancestor", lambda older, newer: (older, newer) == (OLDER, SHA)
    )
    assert judge_run.earlier_runs(SHA) == ([entry] if kept else [])


def test_the_files_of_a_push_are_counted_from_the_push_before_it(commands: SimpleNamespace) -> None:
    commands.answers = [
        done(out=f"{'c' * 40}\n{SHA}\n{OLDER}\n{'d' * 40}\n"),
        done(out="a\nb.cpp\0c.md\0"),
    ]
    assert (
        (judge_run.pushed_files(SHA), commands.calls[1][-2:])
        == (["a\nb.cpp", "c.md"], [OLDER, SHA])
    )


@pytest.mark.parametrize(("reflog", "message"), [
    (f"{OLDER}\n", "is not in the reflog of refs/remotes/origin/main"),
    ("", "is not in the reflog of refs/remotes/origin/main"),
    (f"{OLDER}\n{SHA}\n", "holds nothing from before"),
])
def test_a_push_whose_files_are_unknown_raises(
    commands: SimpleNamespace, reflog: str, message: str
) -> None:
    commands.answers = [done(out=reflog)]
    with pytest.raises(RuntimeError, match=message):
        judge_run.pushed_files(SHA)
