import json
from pathlib import Path

import pytest

import guard_task
import rules
import run_guard

CLAUDE = Path(rules.__file__).resolve().parents[1]


@pytest.mark.parametrize(("data", "expected"), [({"agent_id": "a1"}, True), ({"agent_id": ""}, False), ({}, False)])
def test_an_event_from_an_agent_is_known_by_its_id(data, expected):
    assert rules.from_agent(data) is expected


@pytest.mark.parametrize(("environment", "expected"), [("/project", "/project"), ("", "/folder")])
def test_the_project_folder_is_the_one_claude_code_names_or_the_current_one(monkeypatch, environment, expected):
    monkeypatch.setenv("CLAUDE_PROJECT_DIR", environment)
    assert rules.project_dir({"cwd": "/folder"}) == Path(expected)


@pytest.mark.parametrize(("data", "expected"), [({"scratchpad_dir": "/s"}, Path("/s/hook_stamps")), ({}, None)])
def test_what_was_shown_is_recorded_in_the_scratchpad(data, expected):
    assert rules.stamp_dir(data) == expected


def test_without_a_scratchpad_a_rule_is_always_shown():
    assert [rules.first_time({}, "a"), rules.first_time({}, "a")] == [True, True]


def test_a_refusal_gives_its_reasons_and_rules(capsys):
    rules.deny(["one", "two"], ["rule"])
    assert json.loads(capsys.readouterr().out)["hookSpecificOutput"] == {
        "hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": "one\ntwo", "additionalContext": "rule",
    }


def test_a_refusal_with_no_rules_gives_only_its_reasons(capsys):
    rules.deny(["one"], [])
    assert "additionalContext" not in json.loads(capsys.readouterr().out)["hookSpecificOutput"]


@pytest.mark.parametrize(("event", "expected"), [
    ({"tool_name": "Edit", "tool_input": {"file_path": f"{CLAUDE}/hooks/rules.py"}}, True),
    ({"tool_name": "NotebookEdit", "tool_input": {"notebook_path": f"{CLAUDE}/a.ipynb"}}, True),
    ({"tool_name": "Edit", "tool_input": {"file_path": f"{CLAUDE}/../src/main.cpp"}}, False),
    ({"tool_name": "Edit", "tool_input": {}}, False),
    ({"tool_name": "Edit"}, False),
    ({"tool_name": "Bash", "tool_input": {"file_path": f"{CLAUDE}/hooks/rules.py"}}, False),
    ({"tool_name": "Edit", "agent_id": "a1", "tool_input": {"file_path": f"{CLAUDE}/hooks/rules.py"}}, False),
])
def test_only_an_edit_of_claudes_own_files_repairs_a_hook(event, expected):
    assert run_guard.repairs_tooling(json.dumps(event)) is expected


def test_an_event_that_is_not_json_repairs_nothing():
    assert run_guard.repairs_tooling("{") is False


def test_tasks_are_named_by_their_numbers():
    assert guard_task.describe(["1", "2"]) == "#1, #2"
