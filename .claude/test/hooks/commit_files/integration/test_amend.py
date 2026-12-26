from collections.abc import Callable
from pathlib import Path

import pytest

import commit_files
import guard_bash

MAIN = "src/main.cpp"


@pytest.fixture(name="read")
def fixture_read(
    repository: Path, git: Callable[..., str]
) -> Callable[[str], commit_files.Commit]:
    (repository / MAIN).write_text("int main() { return 1; }\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Change it")
    (repository / MAIN).write_text("int main() { return 1; }\nint a;\n")

    def run(command: str) -> commit_files.Commit:
        calls = list(guard_bash.git_calls(command, repository, repository))
        return commit_files.read(calls, repository, ())

    return run


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git commit -m x", "HEAD"),
        ("git commit --amend -m x", "HEAD~1"),
        ("git commit --am -m x", "HEAD~1"),
        ("git commit -a --amend", "HEAD~1"),
        ("cd src && git commit --amend", "HEAD~1"),
        ("cd $D && git commit --amend", "HEAD~1"),
        ("git commit -m x || git commit --amend", "HEAD~1"),
        ("git -C / commit --amend && git commit -m x", "HEAD"),
        ("git log --amend; git commit -m x", "HEAD"),
    ],
)
def test_a_commit_is_compared_with_the_one_it_will_follow(
    read: Callable[[str], commit_files.Commit],
    repository: Path,
    git: Callable[..., str],
    command: str,
    expected: str,
) -> None:
    parent = git(repository, "rev-parse", expected).strip()
    assert read(command).sides == [(parent, None)]


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git commit -m x", {}),
        ("git commit -a", {MAIN: {2}}),
        ("git commit --amend -m x", {MAIN: {1}}),
        ("git commit --amend -a", {MAIN: {1, 2}}),
        (f"git commit --amend {MAIN}", {MAIN: {1, 2}}),
        ("git commit --amend README.md", {MAIN: {1}, "README.md": set()}),
    ],
)
def test_an_amended_commit_holds_what_the_one_it_replaces_held(
    read: Callable[[str], commit_files.Commit],
    repository: Path,
    command: str,
    expected: dict[str, set[int]],
) -> None:
    held = commit_files.entries(repository, read(command))
    assert {path: added for path, _, added, _ in held} == expected


def test_the_first_commit_of_all_holds_every_file(
    read: Callable[[str], commit_files.Commit], repository: Path, git: Callable[..., str]
) -> None:
    git(repository, "reset", "--quiet", "--hard", "HEAD~1")
    held = commit_files.entries(repository, read("git commit --amend"))
    assert [path for path, _, _, _ in held] == git(repository, "ls-files").splitlines()


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git commit --amend", ["Change it"]),
        ("git commit --amend --no-edit", ["Change it"]),
        (f"git commit --amend --no-edit {MAIN}", ["Change it"]),
        ("git -C src commit --amend -a", ["Change it"]),
        ("git commit --amend --squash HEAD~1", ["Change it"]),
        ("git commit --amend -m 'Say more'", ["Say more"]),
        ("git commit --amend -F - <<'EOF'\nSay more\nEOF", ["Say more"]),
        ("git commit -C HEAD~1", ["Start"]),
        ("git commit -aCHEAD~1", ["Start"]),
        ("git commit -c HEAD~1", ["Start"]),
        ("git commit --reuse-message=HEAD~1", ["Start"]),
        ("git commit --reedit-message HEAD~1", ["Start"]),
        ("git commit --amend -C HEAD~1", ["Start"]),
        ("git commit -C HEAD -C HEAD~1", ["Start"]),
        ("C=HEAD~1; git commit -C $C", ["Start"]),
        ("git commit -C $C", []),
        ("git commit -C none", []),
        ("git commit --amend --fixup HEAD~1", []),
        ("git -C / commit --amend", []),
        ("git commit", []),
    ],
)
def test_a_message_that_is_kept_is_read_from_its_commit(
    read: Callable[[str], commit_files.Commit], command: str, expected: list[str]
) -> None:
    commit = read(command)
    said = [message.strip() for message in commit.messages]
    assert (said, commit.unread) == (expected, not expected)


def test_a_command_that_holds_no_commit_cannot_be_judged(
    read: Callable[[str], commit_files.Commit]
) -> None:
    with pytest.raises(commit_files.Unread, match="which files the text that names git commit"):
        read("git status")
