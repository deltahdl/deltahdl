import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import github
import red_runs

Runs = Callable[..., None]
GOES = ("deltahdl.yml", None)
PASSED = ("deltahdl.yml", "SUCCESS")
FAILED = ("deltahdl.yml", "FAILURE", ("lint",))


@pytest.mark.parametrize(
    ("told", "numbers"),
    [
        ([], []),
        ([PASSED, FAILED], []),
        ([("claude_hooks.yml", None)], []),
        ([("claude_hooks.yml", None), GOES, PASSED], [8]),
        ([GOES, GOES], [8, 7]),
    ],
)
def test_the_runs_of_deltahdl_yml_that_have_not_ended_are_found(
    repository: Path, runs: Runs, told: list[tuple[Any, ...]], numbers: list[int]
) -> None:
    runs(*told)
    assert [run.number for run in red_runs.seen(repository).going] == numbers


@pytest.mark.parametrize(
    ("told", "names"),
    [
        ([PASSED, FAILED], []),
        ([FAILED, PASSED], ["lint"]),
        ([("deltahdl.yml", "CANCELLED", ("build",)), FAILED], ["lint"]),
        ([("deltahdl.yml", None, ("build",)), FAILED], ["build", "lint"]),
        ([("deltahdl.yml", None), PASSED, FAILED], []),
        ([("claude_hooks.yml", "FAILURE", ("test-rules",)), FAILED], ["test-rules", "lint"]),
        ([("deltahdl.yml", "STARTUP_FAILURE")], ["deltahdl.yml"]),
        ([("deltahdl.yml", "TIMED_OUT", ("build",))], ["build"]),
        ([("deltahdl.yml", "ACTION_REQUIRED")], ["deltahdl.yml"]),
    ],
)
def test_what_fails_is_read_from_the_last_run_of_each_workflow_that_ended(
    repository: Path, runs: Runs, told: list[tuple[Any, ...]], names: list[str]
) -> None:
    runs(*told)
    assert [failure.name for failure in red_runs.seen(repository).failures] == names


def test_a_workflow_that_is_gone_fails_no_more(repository: Path, runs: Runs) -> None:
    runs(FAILED)
    (repository / ".github/workflows/deltahdl.yml").unlink()
    assert not red_runs.seen(repository).failures


@pytest.fixture(name="ask_twice")
def fixture_ask_twice(repository: Path, runs: Runs) -> Callable[..., list[str]]:
    def ask(*told: tuple[Any, ...], between: Callable[[], Any] = lambda: None) -> list[str]:
        runs(*told)
        red_runs.seen(repository)
        kept = repository / ".git" / red_runs.KEPT
        held = kept.read_text() if kept.is_file() else None
        runs(PASSED)
        if held is not None:
            kept.write_text(held)
        between()
        return [failure.name for failure in red_runs.seen(repository).failures]

    return ask


def test_the_answer_is_kept_once_every_run_has_ended(ask_twice: Callable[..., list[str]]) -> None:
    assert ask_twice(FAILED) == ["lint"]


def test_github_is_asked_again_while_a_run_goes_on(ask_twice: Callable[..., list[str]]) -> None:
    assert not ask_twice(("claude_hooks.yml", None), FAILED)


def test_github_is_asked_again_once_the_answer_is_thrown_away(
    ask_twice: Callable[..., list[str]], repository: Path
) -> None:
    assert not ask_twice(FAILED, between=lambda: red_runs.forget(repository))


def test_github_is_asked_again_after_the_next_push(
    ask_twice: Callable[..., list[str]], push_nothing: Callable[[], str]
) -> None:
    assert not ask_twice(FAILED, between=push_nothing)


@pytest.mark.parametrize(("seconds", "kept"), [(0, False), (red_runs.STARTING_SECONDS, True)])
def test_the_answer_is_kept_only_once_the_runs_of_the_push_can_be_listed(
    repository: Path, runs: Runs, push_nothing: Callable[[], str],
    monkeypatch: pytest.MonkeyPatch, seconds: int, kept: bool,
) -> None:
    push_nothing()
    runs((*FAILED, "origin/main~1"))
    now = time.time()
    monkeypatch.setattr(time, "time", lambda: now + seconds)
    red_runs.seen(repository)
    assert (repository / ".git" / red_runs.KEPT).is_file() is kept


def test_a_repository_that_never_pushed_was_not_pushed_just_now(
    repository: Path, git: Callable[..., str]
) -> None:
    git(repository, "reflog", "expire", "--expire=all", "--all")
    assert red_runs.pushed_long_ago(repository)


def test_the_pushes_are_listed_the_newest_first(
    repository: Path, git: Callable[..., str], push_nothing: Callable[[], str]
) -> None:
    made = [push_nothing(), push_nothing()]
    git(repository, "update-ref", "-m", "fetch", "refs/remotes/origin/main", "HEAD~1")
    assert red_runs.pushes(repository)[:2] == made[::-1]


@pytest.mark.usefixtures("github_is_down")
def test_no_answer_of_github_is_an_error(repository: Path) -> None:
    with pytest.raises(github.Unanswered, match="GitHub did not say"):
        red_runs.deltahdl_runs(repository)


@pytest.mark.parametrize(("run", "expected"), [(GOES, True), (PASSED, False)])
def test_deltahdl_yml_runs_until_its_run_has_ended(
    repository: Path, runs: Runs, run: tuple[Any, ...], expected: bool
) -> None:
    runs(run)
    assert red_runs.deltahdl_runs(repository) is expected


def test_the_answer_is_kept_in_one_place_for_every_worktree(
    repository: Path, git: Callable[..., str], tmp_path: Path
) -> None:
    git(repository, "worktree", "add", "--quiet", "-b", "other", str(tmp_path / "tree"))
    places = [red_runs.git_folder(root).resolve() for root in (tmp_path / "tree", repository)]
    assert places == [(repository / ".git").resolve()] * 2
