import re
from collections.abc import Callable
from pathlib import Path

import pytest

import commit_files
import guard_bash

MAIN = "src/main.cpp"
UNREAD = "The hook cannot tell what git {} leaves staged, so it cannot judge what the commit holds"
STAGING = (
    "rm README.md",
    "rm --cached README.md",
    "mv README.md read.md",
    "reset --soft HEAD~1",
    "reset HEAD~1",
    "reset --hard main~1",
    f"reset HEAD~1 -- {MAIN}",
    f"reset -q HEAD~1 {MAIN}",
    "reset -p HEAD~1",
    "reset :/Start",
    "reset $X",
    "apply --index a.patch",
    "apply --cached a.patch",
    "apply --cach a.patch",
    "apply --3way a.patch",
    "apply -3 a.patch",
    f"checkout HEAD~1 {MAIN}",
    f"checkout HEAD~1 -- {MAIN}",
    "checkout -p HEAD~1",
    "checkout HEAD~1",
    "checkout -",
    "checkout -b new HEAD~1",
    "checkout --orphan new",
    "checkout $X",
    "switch -",
    "switch HEAD~1 --detach",
    "switch -c new HEAD~1",
    "switch --create new HEAD~1",
    "switch --orphan new",
    f"restore --staged --source=HEAD~1 {MAIN}",
    f"restore --stag --sour HEAD~1 {MAIN}",
    f"restore -SW -s HEAD~1 {MAIN}",
    f"restore -Ss $X {MAIN}",
    "stash pop",
    "stash apply --index",
    "stash branch new",
    "stash $X",
    "am a.patch",
    "bisect good",
    "cherry-pick HEAD~1",
    "cherry-pick --no-commit HEAD~1",
    "history split HEAD",
    "merge --squash HEAD~1",
    "pull",
    "read-tree HEAD~1",
    "rebase HEAD~1",
    "revert --no-commit HEAD",
    "submodule add a",
    "symbolic-ref HEAD refs/heads/new",
    "update-index --add a",
    "update-ref HEAD HEAD~1",
    "an-alias",
)


@pytest.fixture(name="messages")
def fixture_messages(repository: Path, git: Callable[..., str]) -> Callable[[str], list[str]]:
    git(repository, "commit", "--quiet", "--allow-empty", "--message", "Change nothing")

    def run(command: str) -> list[str]:
        calls = list(guard_bash.git_calls(command, repository, repository))
        return commit_files.read(calls, repository, ()).messages

    return run


@pytest.mark.parametrize(
    ("command", "name"),
    [
        *((f"git {words}", words.split()[0]) for words in STAGING),
        ("git $C README.md", "${C}"),
        ("X=HEAD~1; git reset $X", "reset"),
        ("cd $D; git rm README.md", "rm"),
        ("cd src; git rm main.cpp", "rm"),
        ("bash -c 'git rm README.md'", "rm"),
        ("ls | xargs git reset", "reset"),
        ("git commit -m a; git rm README.md", "rm"),
    ],
)
def test_a_command_that_may_stage_something_is_not_judged_with_a_commit_after_it(
    messages: Callable[[str], list[str]], command: str, name: str
) -> None:
    with pytest.raises(commit_files.Unread, match=re.escape(UNREAD.format(name))):
        messages(f"{command} && git commit -m x")


@pytest.mark.parametrize(
    "command",
    [
        "git status",
        "git diff --cached --check",
        "git log -1",
        "git fetch && git rev-parse HEAD",
        "git stash list",
        "git stash show",
        "git stash",
        "git stash push -- src",
        "git restore --staged src",
        "git restore --staged --source=HEAD src",
        "git restore --staged main",
        "git restore --source=HEAD~1 README.md",
        "git reset",
        "git reset --hard",
        "git reset -q HEAD src",
        "git reset -q @",
        f"git reset -q {MAIN}",
        "git reset -q -- $F",
        "X=HEAD; git reset $X",
        "git checkout -- $F",
        f"git checkout {MAIN}",
        "git checkout HEAD README.md",
        "git checkout -b new",
        "git checkout --detach",
        "git switch -c new",
        "git apply a.patch",
        "git apply -p3 -C3 a.patch",
        "ls | xargs git diff",
        "git -C / rm README.md",
        "git --version",
        "echo git rm README.md",
    ],
)
def test_a_command_that_stages_nothing_new_may_stand_before_a_commit(
    messages: Callable[[str], list[str]], command: str
) -> None:
    assert messages(f"{command} && git commit -m x") == ["x"]


def test_a_command_that_stages_something_may_stand_after_the_last_commit(
    messages: Callable[[str], list[str]]
) -> None:
    assert messages("git commit -m x && git stash pop && git rebase HEAD~1") == ["x"]
