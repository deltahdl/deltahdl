from pathlib import Path

import pytest

import commit_makers
import guard_bash

ROOT = Path("/repository")


def told(command: str) -> list[str]:
    return commit_makers.problems(guard_bash.git_calls(command, ROOT, ROOT), ROOT)


def refused(command: str) -> list[str]:
    return [problem.split()[1] for problem in told(command)]


@pytest.mark.parametrize(
    "words",
    [
        "am a.patch",
        "am -3 a.patch",
        "am -Shelp a.patch",
        "am --continue",
        "am -r",
        "cherry-pick a",
        "cherry-pick -x a",
        "cherry-pick a..b",
        "cherry-pick --ff a",
        "cherry-pick -Snope a",
        "cherry-pick -m 1 a",
        "cherry-pick --no-commit --commit a",
        "cherry-pick --continue",
        "cherry-pick --skip",
        "cherry-pick $NO_COMMIT a",
        "citool",
        "fast-import",
        "filter-branch --tree-filter ls",
        "gui",
        "history fixup HEAD~1",
        "merge a",
        "merge",
        "merge -n a",
        "merge --no-ff a",
        "merge -m --no-commit a",
        "merge -F --squash a",
        "merge -s ours a",
        "merge --no-commit --commit a",
        "merge --squash --no-squash a",
        "merge --ff-only --no-ff a",
        "merge --ff-only --ff a",
        "merge --continue",
        "pull",
        "pull origin main",
        "pull --no-rebase",
        "pull --rebase --no-rebase",
        "pull --rebase=false",
        "pull --rebase=$X",
        "pull -rfalse",
        "quiltimport",
        "replay --advance main a..b",
        "revert a",
        "revert --no-edit a b",
        "revert --continue",
        "subtree pull -P a b c",
    ],
)
def test_a_command_that_makes_a_commit_by_itself_is_refused(words: str) -> None:
    assert refused(f"git {words}") == [words.split()[0]]


@pytest.mark.parametrize(
    "words",
    [
        "am --abort",
        "am --quit",
        "am --show-current-patch=diff",
        "cherry-pick -n a",
        "cherry-pick -xn a",
        "cherry-pick --no-commit a",
        "cherry-pick --no-com a",
        "cherry-pick --abort",
        "cherry-pick --quit",
        "cherry-pick -h",
        "history --help",
        "history drop --dry-run a",
        "merge --no-commit a",
        "merge --no-commit --no-ff a",
        "merge --squash a",
        "merge --ff-only a",
        "merge --abort",
        "merge --quit",
        "pull --ff-only",
        "pull --rebase",
        "pull --rebase=true",
        "pull --rebase=merges origin main",
        "pull -r",
        "pull -rinteractive",
        "pull --no-commit",
        "pull --squash",
        "pull --dry-run",
        "revert -n a",
        "revert -sn a",
        "revert --no-commit a",
        "revert --abort",
        "rebase a",
        "rebase -i a",
        "rebase --continue",
        "rebase --exec 'git log -1' a",
        "commit -m a",
        "status",
        "stash",
        "tag -a -m a b",
        "reset --hard a",
    ],
)
def test_a_command_that_makes_none_or_replays_judged_ones_goes_through(words: str) -> None:
    assert not told(f"git {words}")


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git revert a; git revert b", ["revert"]),
        ("git stash; git merge a && git cherry-pick b", ["merge", "cherry-pick"]),
        ("git fetch && git merge --ff-only origin/main", []),
        ("bash -c 'git revert a'", ["revert"]),
        ("echo a | xargs git cherry-pick", ["cherry-pick"]),
        ("for each in a b; do git cherry-pick $each; done", ["cherry-pick"]),
        ("git rebase --exec 'git cherry-pick a' b", ["cherry-pick"]),
        ("git rebase -x 'ls; git merge a' b", ["merge"]),
        ("git merge --exec 'git revert a' b", ["merge"]),
        ("git -C / cherry-pick a", []),
        ("cd / && git merge a", []),
        ("cd $FOLDER && git merge a", ["merge"]),
        ("echo git merge a", []),
        ("grep 'git merge' a", []),
    ],
)
def test_a_commit_is_made_by_git_commit_alone_wherever_it_stands(
    command: str, expected: list[str]
) -> None:
    assert refused(command) == expected


@pytest.mark.parametrize(
    ("name", "way"),
    [
        ("am", "Apply the patch with git apply --index, then commit what is staged"),
        ("cherry-pick", "Run it with --no-commit, then commit what is staged"),
        ("merge", "Run it with --no-commit, or with --ff-only"),
        ("pull", "Run it with --ff-only or --rebase"),
        ("revert", "Run it with --no-commit, then commit what is staged"),
        ("history", "Stage the change, then commit what is staged"),
    ],
)
def test_each_is_told_how_the_commit_is_made_instead(name: str, way: str) -> None:
    assert way in told(f"git {name} a")[0]
