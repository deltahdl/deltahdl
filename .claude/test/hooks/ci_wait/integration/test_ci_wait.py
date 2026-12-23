import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import ci_wait
import rules

Hook = Callable[..., dict[str, Any]]


@pytest.fixture(name="wait")
def fixture_wait(run_hook: Callable[..., str], repository: Path) -> Hook:
    def run(mode: str, **event: Any) -> dict[str, Any]:
        sent = {"cwd": str(repository), "session_id": "one", **event}
        printed = run_hook("ci_wait.py", sent, mode)
        return json.loads(printed) if printed else {}

    return run


@pytest.fixture(name="refused")
def fixture_refused(wait: Hook) -> Callable[..., bool]:
    def run(**event: Any) -> bool:
        answered = wait("hook-pre", **event).get("hookSpecificOutput", {})
        return bool(answered.get("permissionDecisionReason") == rules.CI_RULES)

    return run


def test_a_call_goes_through_when_no_run_was_ever_watched(refused: Callable[..., bool]) -> None:
    assert not refused(tool_name="Read")


def test_a_call_goes_through_once_the_watch_has_ended(
    refused: Callable[..., bool], repository: Path
) -> None:
    (repository / ".git" / ci_wait.LOCK).touch()
    assert not refused(tool_name="Read")


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize(
    "event", [{"tool_name": "Read"}, {"tool_name": "TaskUpdate"}, {"agent_id": "a1"}]
)
def test_every_call_is_refused_while_ci_runs(
    refused: Callable[..., bool], event: dict[str, str]
) -> None:
    assert refused(**event)


@pytest.mark.usefixtures("ci_runs")
def test_what_the_user_asks_for_while_ci_runs_is_done_until_the_turn_ends(
    wait: Hook, refused: Callable[..., bool]
) -> None:
    told = wait("hook-prompt", prompt="Show me the open issues")["hookSpecificOutput"]
    during = [refused(), refused(session_id="two")]
    wait("hook-stop")
    assert (told["additionalContext"], during, refused()) == (
        rules.CI_ASKED_RULES, [False, True], True
    )


@pytest.mark.usefixtures("ci_runs")
def test_the_reminder_is_dropped_while_ci_runs(wait: Hook, refused: Callable[..., bool]) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    answered = wait("hook-prompt", prompt=f"{rules.CONTINUE_START}: read the state file")
    assert (answered, refused()) == ({"decision": "block", "reason": rules.CI_RULES}, True)


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize(
    "opening", ["<task-notification>", '<agent-message from="a">', '<cross-session-message id="b">']
)
def test_a_message_not_from_the_user_asks_for_nothing(
    wait: Hook, refused: Callable[..., bool], opening: str
) -> None:
    answered = wait("hook-prompt", prompt=f"{opening}\nList the issues")
    assert (answered, refused()) == ({}, True)


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize("opening", ci_wait.NOTICES)
def test_a_message_not_from_the_user_leaves_what_the_user_asked_for_open_until_the_turn_ends(
    wait: Hook, refused: Callable[..., bool], opening: str
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    answered = wait("hook-prompt", prompt=f"{opening} An agent finished")
    during = refused()
    wait("hook-stop")
    assert (answered, during, refused()) == ({}, False, True)


def test_the_verdicts_notice_ends_what_the_user_asked_for_during_the_run(
    wait: Hook, repository: Path
) -> None:
    ci_wait.asked_path(repository).write_text("one")
    wait("hook-prompt", prompt="<task-notification> The watch has ended")
    assert not ci_wait.asked(repository, "one")


@pytest.mark.parametrize("prompt", ["Show me the open issues", rules.CONTINUE_START])
def test_a_prompt_sent_while_no_run_is_watched_is_left_alone(wait: Hook, prompt: str) -> None:
    assert not wait("hook-prompt", prompt=prompt)


def test_the_reminder_autopilot_asks_for_is_the_one_dropped() -> None:
    assert f"whose prompt reads: {rules.CONTINUE_START}: read" in rules.CONTINUE_RULES


@pytest.mark.parametrize("arguments", [(), ("other",), ("hook-pre", "more")])
def test_the_hook_names_what_it_takes(
    run_hook: Callable[..., str], arguments: tuple[str, ...]
) -> None:
    with pytest.raises(SystemExit, match="usage: ci_wait.py hook-pre"):
        run_hook("ci_wait.py", {}, *arguments)
