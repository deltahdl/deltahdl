import json
import time
from collections.abc import Callable
from pathlib import Path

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
if sys.argv[sys.argv.index("--workflow") + 1] != "deltahdl.yml":
    sys.exit("asked about another workflow")
print({printed!r})
"""
Github = Callable[..., list[float]]
Change = Callable[[str], Path]


@pytest.fixture(name="change")
def fixture_change(repository: Path, git: Callable[..., str]) -> Change:
    folder = repository / ".github/workflows"
    folder.mkdir(parents=True)
    for name, path in (("deltahdl", "src/**"), ("tools", "scripts/**")):
        (folder / f"{name}.yml").write_text(WORKFLOW.format(name=name, path=path))
    git(repository, "add", "--all")
    git(repository, "commit", "--quiet", "--message", "Add the workflows")
    git(repository, "push", "--quiet", "origin", "main")

    def commit(name: str) -> Path:
        (repository / name).write_text("Changed.\n")
        git(repository, "add", "--all")
        git(repository, "commit", "--quiet", "--message", "Change it")
        return repository

    return commit


@pytest.fixture(name="github")
def fixture_github(
    tmp_path: Path, program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch
) -> Github:
    def answer(failures: int, *statuses: str) -> list[float]:
        path, waits = tmp_path / "asked.json", list[float]()
        path.write_text("0")
        monkeypatch.setattr(time, "sleep", waits.append)
        runs = [{"databaseId": 7 + at, "status": said} for at, said in enumerate(statuses)]
        printed = json.dumps(runs)
        program("gh", ANSWER.format(path=str(path), failures=failures, printed=printed))
        return waits

    return answer


@pytest.mark.parametrize("status", ["queued", "in_progress"])
@pytest.mark.parametrize("name", ["src/main.cpp", "src/na\u00efve.cpp"])
def test_a_push_that_starts_deltahdl_yml_waits_for_its_unfinished_run(
    change: Change, github: Github, status: str, name: str
) -> None:
    github(0, "completed", status)
    told = push_runs.problems(change(name), ["HEAD"])
    assert "would start deltahdl.yml, and run 8 of it has not ended" in told[0]


def test_a_push_goes_out_once_every_run_of_deltahdl_yml_has_ended(
    change: Change, github: Github
) -> None:
    github(0, "completed", "completed")
    assert not push_runs.problems(change("src/main.cpp"), ["HEAD"])


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_push_waits_for_a_run_that_is_watched_before_github_lists_it(
    change: Change, github: Github
) -> None:
    github(0)
    told = push_runs.problems(change("src/main.cpp"), ["HEAD"])
    assert "the run of the last push has not ended" in told[0]


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize("name", ["README.md", "scripts/tool.py"])
def test_a_push_that_does_not_start_deltahdl_yml_never_waits(
    change: Change, github: Github, name: str
) -> None:
    github(len(push_runs.DELAYS) + 1, "in_progress")
    assert not push_runs.problems(change(name), ["HEAD"])


def test_a_repository_without_deltahdl_yml_holds_no_push(
    repository: Path, git: Callable[..., str], github: Github
) -> None:
    github(0, "in_progress")
    (repository / "src/main.cpp").write_text("Changed.\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Change it")
    assert not push_runs.problems(repository, ["HEAD"])


def test_a_push_that_github_says_nothing_of_waits(change: Change, github: Github) -> None:
    waits = github(len(push_runs.DELAYS) + 1)
    told = push_runs.problems(change("src/main.cpp"), ["HEAD"])
    paused = [wait for wait in waits if wait >= 1]
    assert ("no network" in told[0], paused) == (True, list(push_runs.DELAYS))


def test_github_is_asked_again_after_a_failure(change: Change, github: Github) -> None:
    github(1, "in_progress")
    assert "run 7 of it has not ended" in push_runs.problems(change("src/main.cpp"), ["HEAD"])[0]


@pytest.mark.parametrize(
    "command", ["git push", "git push origin main", "git push origin HEAD:main"]
)
def test_the_push_command_is_refused(
    change: Change, github: Github, reasons: Callable[..., str], command: str
) -> None:
    change("src/notes.txt")
    github(0, "in_progress")
    assert "run 7 of it has not ended" in reasons(command)
