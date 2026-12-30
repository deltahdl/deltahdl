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
Runs = Callable[..., None]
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


@pytest.mark.parametrize("name", ["src/main.cpp", "src/na\u00efve.cpp"])
def test_a_push_that_starts_deltahdl_yml_waits_for_its_unfinished_run(
    change: Change, runs: Runs, name: str
) -> None:
    root = change(name)
    runs(("deltahdl.yml", None), ("deltahdl.yml", "SUCCESS"))
    told = push_runs.problems(root, ["HEAD"])
    assert "would start deltahdl.yml, and run 8 of it has not ended" in told[0]


@pytest.mark.parametrize("other", [("deltahdl.yml", "FAILURE"), ("tools.yml", None)])
def test_a_push_goes_out_once_every_run_of_deltahdl_yml_has_ended(
    change: Change, runs: Runs, other: tuple[str, str | None]
) -> None:
    root = change("src/main.cpp")
    runs(other, ("deltahdl.yml", "SUCCESS"))
    assert not push_runs.problems(root, ["HEAD"])


def test_a_push_waits_until_github_lists_the_runs_of_the_last_one(
    change: Change, runs: Runs
) -> None:
    root = change("src/main.cpp")
    runs(("deltahdl.yml", "SUCCESS", (), "origin/main~1"))
    told = push_runs.problems(root, ["HEAD"])
    assert "GitHub lists no run of the last push yet" in told[0]


@pytest.mark.parametrize("name", ["README.md", "scripts/tool.py"])
def test_a_push_that_does_not_start_deltahdl_yml_never_waits(
    change: Change, runs: Runs, name: str
) -> None:
    root = change(name)
    runs(("deltahdl.yml", None))
    assert not push_runs.problems(root, ["HEAD"])


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_repository_without_deltahdl_yml_holds_no_push(
    repository: Path, git: Callable[..., str]
) -> None:
    (repository / "src/main.cpp").write_text("Changed.\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Change it")
    assert not push_runs.problems(repository, ["HEAD"])


def test_a_push_that_github_says_nothing_of_waits(change: Change, runs: Runs) -> None:
    root = change("src/main.cpp")
    runs(down=True)
    told = push_runs.problems(root, ["HEAD"])
    assert "whether a run of it is going is unknown: GitHub did not say" in told[0]


@pytest.mark.parametrize(
    "command", ["git push", "git push origin main", "git push origin HEAD:main"]
)
def test_the_push_command_is_refused(
    change: Change, runs: Runs, reasons: Callable[..., str], command: str
) -> None:
    change("src/notes.txt")
    runs(("deltahdl.yml", None))
    assert "run 7 of it has not ended" in reasons(command)
