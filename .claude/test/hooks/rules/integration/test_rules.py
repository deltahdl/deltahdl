import io
import json
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import rules

MAIN = "src/main.cpp"
START = "int main() { return 0; }\n"
MARKED = "<<<<<<< one\nint a;\n=======\nint b;\n>>>>>>> two\n"
ODD = (
    "src/a b.cpp",
    'src/a"b.cpp',
    "src/a\\b.cpp",
    "src/a\tb.cpp",
    "src/a\nb.cpp",
    "src/na\u00efve.cpp",
)


@pytest.fixture(name="event")
def fixture_event(scratch: Path) -> dict[str, Any]:
    return {"scratchpad_dir": str(scratch)}


def test_the_event_is_read_from_standard_input(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "stdin", io.StringIO('{"tool_name": "Bash"}'))
    assert rules.read_input() == {"tool_name": "Bash"}


def test_a_rule_is_shown_the_first_time_only(event: dict[str, Any]) -> None:
    assert [
        rules.first_time(event, "a b/c"),
        rules.first_time(event, "a b/c"),
        rules.first_time(event, "a"),
    ] == [True, False, True]


def test_a_block_is_given_once_and_a_new_one_still_is(event: dict[str, Any]) -> None:
    assert [rules.once(event, ["one"]), rules.once(event, ["one", "two"])] == [["one"], ["two"]]


def test_the_rules_shown_are_forgotten_together(event: dict[str, Any]) -> None:
    rules.first_time(event, "a b/c")
    rules.clear_stamps(event)
    assert rules.first_time(event, "a b/c")


@pytest.mark.parametrize("scratchpad", [True, False])
def test_there_is_nothing_to_forget_before_a_rule_was_shown(
    event: dict[str, Any], scratch: Path, scratchpad: bool
) -> None:
    rules.clear_stamps(event if scratchpad else {})
    assert not list(scratch.iterdir())


def test_rules_are_given_to_claude_under_the_name_of_their_event(
    capsys: pytest.CaptureFixture[str],
) -> None:
    rules.emit_context("PostToolUse", ["one", "two"])
    assert json.loads(capsys.readouterr().out) == {
        "hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": "one\n\ntwo"}
    }


def test_git_answers_about_the_repository_it_is_given(repository: Path) -> None:
    assert (
        rules.git(repository, "ls-files", "src")
        == "src/CMakeLists.txt\nsrc/main.cpp\nsrc/spare.cpp\n"
    )


@pytest.mark.parametrize(("name", "expected"), [("README.md", True), ("src/main.cpp", False)])
def test_git_answers_yes_or_no(repository: Path, name: str, expected: bool) -> None:
    assert (
        rules.git_says(repository, "diff", "--no-index", "--quiet", "README.md", name) is expected
    )


def test_files_are_listed_under_their_own_names(
    repository: Path, git: Callable[..., str]
) -> None:
    for name in ODD:
        (repository / name).write_text("int a;\n")
    git(repository, "add", "--all")
    assert rules.git_names(repository, "diff", "--cached", "--name-only") == sorted(ODD)


def test_a_list_without_files_is_empty(repository: Path) -> None:
    assert rules.git_names(repository, "diff", "--name-only") == []


def test_each_changed_file_is_listed_with_what_became_of_it(
    repository: Path, git: Callable[..., str]
) -> None:
    git(repository, "mv", "README.md", ODD[-1])
    (repository / "src/main.cpp").write_text("int a;\n")
    git(repository, "add", "src/main.cpp")
    assert rules.git_states(repository, "--cached") == {
        "README.md": "D", "src/main.cpp": "M", ODD[-1]: "A"
    }


def test_a_name_that_reads_as_a_pattern_stands_for_one_file(
    repository: Path, git: Callable[..., str]
) -> None:
    name = "src/[ms]*.cpp"
    (repository / name).write_text("int a;\n")
    git(repository, "add", "--all")
    assert rules.git_names(repository, "ls-files", "--", rules.literal(name)) == [name]


@pytest.mark.parametrize("ask", [rules.git, rules.git_says])
def test_a_git_command_that_fails_is_reported_with_its_reason(
    repository: Path, ask: Callable[..., Any]
) -> None:
    with pytest.raises(
        rules.GitFailed,
        match="^git show no-such-name exited with status 128: fatal: .*no-such-name",
    ):
        ask(repository, "show", "no-such-name")


def test_a_git_command_that_only_answers_is_not_expected_to_say_no(repository: Path) -> None:
    with pytest.raises(rules.GitFailed, match="exited with status 1"):
        rules.git(repository, "diff", "--no-index", "--quiet", "README.md", "src/main.cpp")


@pytest.mark.parametrize(
    ("sides", "merged", "clashing"),
    [
        ([START, "int b;\n"], "int b;\n", []),
        (["int a;\n", "int b;\n"], MARKED, [MAIN]),
        (["int a;\n", None], "int a;\n", [MAIN]),
    ],
)
def test_two_sides_are_merged_as_git_would_and_each_file_in_conflict_is_named(
    repository: Path,
    git: Callable[..., str],
    sides: list[str | None],
    merged: str,
    clashing: list[str],
) -> None:
    for name, text in zip(("one", "two"), sides):
        git(repository, "switch", "--quiet", "--create", name, "main")
        (repository / MAIN).write_text(text or "")
        if text is None:
            (repository / MAIN).unlink()
        git(repository, "commit", "--quiet", "--allow-empty", "--all", "--message", "Change it")
    tree, found = rules.git_merge(repository, "one", "two")
    assert (git(repository, "show", f"{tree}:{MAIN}"), found) == (merged, clashing)


def test_two_sides_that_share_no_commit_are_merged_too(
    repository: Path, git: Callable[..., str]
) -> None:
    lone = git(repository, "commit-tree", "HEAD^{tree}", "-m", "Start anew").strip()
    whole = git(repository, "rev-parse", "HEAD^{tree}").strip()
    assert rules.git_merge(repository, "HEAD", lone) == (whole, [])
