import io
import json
import sys

import pytest

import rules


@pytest.fixture()
def event(scratch):
    return {"scratchpad_dir": str(scratch)}


def test_the_event_is_read_from_standard_input(monkeypatch):
    monkeypatch.setattr(sys, "stdin", io.StringIO('{"tool_name": "Bash"}'))
    assert rules.read_input() == {"tool_name": "Bash"}


def test_a_rule_is_shown_the_first_time_only(event):
    assert [rules.first_time(event, "a b/c"), rules.first_time(event, "a b/c"), rules.first_time(event, "a")] == [True, False, True]


def test_the_rules_shown_are_forgotten_together(event):
    rules.first_time(event, "a b/c")
    rules.clear_stamps(event)
    assert rules.first_time(event, "a b/c")


@pytest.mark.parametrize("scratchpad", [True, False])
def test_there_is_nothing_to_forget_before_a_rule_was_shown(event, scratch, scratchpad):
    rules.clear_stamps(event if scratchpad else {})
    assert list(scratch.iterdir()) == []


def test_rules_are_given_to_claude_under_the_name_of_their_event(capsys):
    rules.emit_context("PostToolUse", ["one", "two"])
    assert json.loads(capsys.readouterr().out) == {"hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": "one\n\ntwo"}}


def test_git_answers_about_the_repository_it_is_given(repository):
    assert rules.git(repository, "ls-files", "src") == "src/CMakeLists.txt\nsrc/main.cpp\nsrc/spare.cpp\n"


def test_a_status_that_means_no_is_not_a_failure(repository):
    assert rules.git(repository, "diff", "--no-index", "--quiet", "README.md", "src/main.cpp", no=1) is None


@pytest.mark.parametrize("no", [None, 1])
def test_a_git_command_that_fails_is_reported_with_its_reason(repository, no):
    with pytest.raises(rules.GitFailed, match="^git show no-such-name exited with status 128: fatal: .*no-such-name"):
        rules.git(repository, "show", "no-such-name", no=no)
