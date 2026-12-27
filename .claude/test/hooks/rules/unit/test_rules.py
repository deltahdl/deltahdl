import json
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
    ("data", "expected"), [({"scratchpad_dir": "/s"}, Path("/s/hook_stamps")), ({}, None)]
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
