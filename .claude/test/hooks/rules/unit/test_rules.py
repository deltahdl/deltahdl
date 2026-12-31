import json
import os
from pathlib import Path
from typing import Any

import pytest

import rules


@pytest.mark.parametrize(
    ("data", "expected"), [({"agent_id": "a1"}, True), ({"agent_id": ""}, False), ({}, False)]
)
def test_an_event_from_an_agent_is_known_by_its_id(data: dict[str, Any], expected: bool) -> None:
    assert rules.from_agent(data) is expected


@pytest.mark.parametrize(("environment", "expected"), [("/project", "/project"), ("", "/folder")])
def test_the_project_folder_is_the_one_claude_code_names_or_the_current_one(
    monkeypatch: pytest.MonkeyPatch, environment: str, expected: str
) -> None:
    monkeypatch.setenv("CLAUDE_PROJECT_DIR", environment)
    assert rules.project_dir({"cwd": "/folder"}) == Path(expected)


@pytest.mark.parametrize(
    ("data", "expected"),
    [
        ({"scratchpad_dir": "/s"}, Path("/s/hook_stamps")),
        ({"scratchpad_dir": "/s", "agent_id": "a1"}, Path("/s/agents/a1/hook_stamps")),
        ({"agent_id": "a1"}, None),
        ({}, None),
    ],
)
def test_what_was_shown_is_recorded_in_the_scratchpad(
    data: dict[str, Any], expected: Path | None
) -> None:
    assert rules.stamp_dir(data) == expected


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("~", Path.home()),
        ("~/x", Path.home() / "x"),
        ("a/~", Path("a/~")),
        ("~nosuchuser", Path("~nosuchuser")),
        ("~nosuchuser/x", Path("~nosuchuser/x")),
    ],
)
def test_the_home_of_a_user_the_machine_does_not_know_stays_as_written(
    text: str, expected: Path
) -> None:
    assert rules.from_home(text) == expected


@pytest.mark.parametrize(
    ("path", "expected"),
    [
        ("src/a.cpp", "src/a.cpp"),
        ("SRC/a.cpp", "src/a.cpp"),
        ("SRC/new/A.cpp", "src/new/A.cpp"),
        ("../WORK/SRC/a.cpp", "src/a.cpp"),
        ("../WORK/docs/a", "docs/a"),
        ("src", "src"),
        ("docs", "docs"),
        (".", "."),
        ("..", None),
        ("../other/src", None),
    ],
)
def test_a_path_is_placed_by_the_file_the_disk_gives_for_it(
    other_case: Path, path: str, expected: str | None
) -> None:
    asked = Path(os.path.normpath(other_case / path))
    assert rules.place_in(other_case, asked, ("src", "")) == expected


@pytest.mark.parametrize(("path", "expected"), [("src/a", "src/a"), ("SRC/a", "SRC/a")])
def test_a_folder_that_is_not_on_the_disk_is_told_by_its_letters(path: str, expected: str) -> None:
    root = Path("/work/repository")
    assert rules.place_in(root, root / path, ("src", "")) == expected


def test_without_a_scratchpad_a_rule_is_always_shown() -> None:
    assert [rules.first_time({}, "a"), rules.first_time({}, "a")] == [True, True]


def test_blocks_that_fit_are_given_whole() -> None:
    whole = "x" * (rules.TEXT_LIMIT - len("one\n\n") - 1)
    assert rules.fitted(["one", whole]) == f"one\n\n{whole}"


def test_blocks_that_do_not_fit_are_cut_and_say_so() -> None:
    told = rules.fitted(["x" * rules.TEXT_LIMIT])
    assert (len(told), told.endswith(rules.CUT)) == (rules.TEXT_LIMIT - 1, True)


@pytest.mark.parametrize(("more", "cut"), [(0, False), (1, True)])
def test_a_block_as_long_as_the_room_left_beside_others_still_fits(more: int, cut: bool) -> None:
    room = rules.room_beside(["one", "two"])
    assert rules.fitted(["one", "two", "x" * (room + more)]).endswith(rules.CUT) is cut


@pytest.mark.parametrize(
    "line",
    [
        "- To file: a slice crashes",
        "Still to file: h3",
        "The h3 finding is to be filed.",
        "Still to be checked with a small design",
        "- **Still to add:** a case of #5",
        "Still to check after the build: the designs",
        "The case is to be added to #5",
        "#5 (**to add to its body when its turn comes**)",
        "- Noted, **not filed yet**: h3",
        "Found on the way, not yet filed",
        "Five gaps have no issue yet",
    ],
)
def test_a_note_of_a_finding_without_an_issue_is_known_by_its_wording(line: str) -> None:
    told = rules.unfiled("notes.md", f"In hand: #5\n  {line}\nNext: #6")
    assert told == f"{rules.FILE_NOW.format(where='notes.md')}\n\n{line}"


@pytest.mark.parametrize(
    "text",
    [
        "",
        "Filed on 2026-12-29: #5",
        "A new job has to be added to the list by hand",
        "Most headers had to be checked",
        "All of them have to be filed as issues",
        'Nothing goes into a note "to be added" or \'to file\'',
        "The commit leaves nothing to filed work",
    ],
)
def test_a_note_worded_otherwise_is_no_finding(text: str) -> None:
    assert rules.unfiled("notes.md", text) is None


def test_a_refusal_gives_its_reasons_and_rules(capsys: pytest.CaptureFixture[str]) -> None:
    rules.deny(["one", "two"], ["rule"])
    assert json.loads(capsys.readouterr().out)["hookSpecificOutput"] == {
        "hookEventName": "PreToolUse",
        "permissionDecision": "deny",
        "permissionDecisionReason": "one\ntwo",
        "additionalContext": "rule",
    }


def test_a_refusal_with_no_rules_gives_only_its_reasons(capsys: pytest.CaptureFixture[str]) -> None:
    rules.deny(["one"], [])
    assert "additionalContext" not in json.loads(capsys.readouterr().out)["hookSpecificOutput"]
