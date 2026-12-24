import json
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import push_runs

WORKFLOW = """name: {name}
on:
  push:
    branches:
      - main
    paths:
      - {path}
"""
ANSWER = """
path = {path!r}
asked = json.load(open(path)) + 1
json.dump(asked, open(path, "w"))
if asked <= {failures}:
    sys.exit("no network")
print({printed!r})
"""
RUNNING = [{"databaseId": 7, "workflowName": "builds", "status": "in_progress"}]


@pytest.fixture(name="change")
def fixture_change(repository: Path, git: Callable[..., str]) -> Callable[[str], Path]:
    folder = repository / ".github/workflows"
    folder.mkdir(parents=True)
    (folder / "README.txt").write_text("What each workflow does.\n")
    for name, path in (("builds", "src/**"), ("tools", "scripts/**")):
        (folder / f"{name}.yml").write_text(WORKFLOW.format(name=name, path=path))
    git(repository, "add", "--all")
    git(repository, "commit", "--quiet", "--message", "Add the workflows")
    git(repository, "push", "--quiet", "origin", "main")

    def commit(name: str) -> Path:
        (repository / name).write_text("Changed.\n")
        git(repository, "commit", "--quiet", "--all", "--message", "Change it")
        return repository

    return commit


@pytest.fixture(name="github")
def fixture_github(
    tmp_path: Path, program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch
) -> Callable[..., list[float]]:
    def answer(failures: int, runs: list[dict[str, Any]]) -> list[float]:
        path, waits = tmp_path / "asked.json", list[float]()
        path.write_text("0")
        monkeypatch.setattr(time, "sleep", waits.append)
        printed = json.dumps(runs)
        program("gh", ANSWER.format(path=str(path), failures=failures, printed=printed))
        return waits

    return answer


def test_a_push_waits_for_the_unfinished_run_it_would_cancel(
    change: Callable[[str], Path], github: Callable[..., list[float]]
) -> None:
    github(0, RUNNING)
    told = push_runs.problems(change("src/main.cpp"), ["HEAD"])
    assert "it would cancel run 7 of builds:" in told[0]


def test_a_push_goes_out_beside_a_run_it_does_not_touch(
    change: Callable[[str], Path], github: Callable[..., list[float]]
) -> None:
    github(0, RUNNING)
    assert not push_runs.problems(change("scripts/tool.py"), ["HEAD"])


def test_github_is_not_asked_about_a_push_that_starts_no_workflow(
    change: Callable[[str], Path], github: Callable[..., list[float]]
) -> None:
    github(len(push_runs.DELAYS) + 1, RUNNING)
    assert not push_runs.problems(change("README.md"), ["HEAD"])


def test_a_push_that_github_says_nothing_of_waits(
    change: Callable[[str], Path], github: Callable[..., list[float]]
) -> None:
    waits = github(len(push_runs.DELAYS) + 1, [])
    told = push_runs.problems(change("src/main.cpp"), ["HEAD"])
    paused = [wait for wait in waits if wait >= 1]
    assert ("no network" in told[0], paused) == (True, list(push_runs.DELAYS))


def test_a_push_waits_while_it_holds_a_workflow_that_cannot_be_read(
    change: Callable[[str], Path]
) -> None:
    told = push_runs.problems(change(".github/workflows/builds.yml"), ["HEAD"])
    assert ".github/workflows/builds.yml of HEAD cannot be read (" in told[0]


def test_github_is_asked_again_after_a_failure(
    change: Callable[[str], Path], github: Callable[..., list[float]]
) -> None:
    github(1, RUNNING)
    assert "run 7 of builds" in push_runs.problems(change("src/main.cpp"), ["HEAD"])[0]
