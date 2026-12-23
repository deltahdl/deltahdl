import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import ci_wait
import red_runs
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
        answered = wait("hook-pre", **{"tool_name": "TaskUpdate", **event})
        told = answered.get("hookSpecificOutput", {}).get("permissionDecisionReason", "")
        return bool(told.startswith(rules.CI_RULES))

    return run


def bash(command: str) -> dict[str, Any]:
    return {"tool_name": "Bash", "tool_input": {"command": command}}


def test_a_call_goes_through_when_no_run_was_ever_watched(refused: Callable[..., bool]) -> None:
    assert not refused()


def test_a_call_goes_through_once_the_watch_has_ended(
    refused: Callable[..., bool], repository: Path
) -> None:
    (repository / ".git" / red_runs.LOCK).touch()
    assert not refused()


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize(
    "event",
    [
        {"tool_name": "TaskUpdate"},
        {"tool_name": "SendMessage"},
        {"tool_name": "Monitor", "tool_input": {"command": "ls"}},
        bash("git commit --message Work"),
        bash("git push origin main"),
        bash("gh issue view 5 && git add --all"),
        bash("gh issue delete 5"),
        bash("gh run rerun 5"),
        bash("python3 close.py 5"),
        bash("gh issue view 5 > src/main.cpp"),
    ],
)
def test_a_call_that_is_no_issue_work_is_refused_while_ci_runs(
    refused: Callable[..., bool], event: dict[str, Any]
) -> None:
    assert refused(**event)


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize(
    "event",
    [
        {"tool_name": "Read"},
        {"tool_name": "Agent"},
        {"tool_name": "Read", "agent_id": "a1"},
        bash("git log --oneline -5"),
        bash("gh issue view 5 --json state"),
        bash("gh issue create --title A --body-file - <<'EOF'\nIt runs `git push` $(now).\nEOF"),
        bash("gh issue edit 5 --add-blocked-by 6"),
        bash("for n in 5 6; do gh issue close $n --reason completed; done"),
        bash("gh issue comment 5 --body Shown"),
        bash("gh issue reopen 5"),
        bash("gh label create §4.4"),
        bash("python3 .claude/scripts/lrm.py related 4.4 --term region"),
    ],
)
def test_issue_work_goes_on_while_ci_runs(
    refused: Callable[..., bool], event: dict[str, Any]
) -> None:
    assert not refused(**event)


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize("tool", ["Edit", "Write"])
def test_only_a_file_of_the_scratchpad_is_written_while_ci_runs(
    refused: Callable[..., bool], repository: Path, scratch: Path, tool: str
) -> None:
    written = [
        refused(tool_name=tool, tool_input={"file_path": str(path)}, scratchpad_dir=str(scratch))
        for path in (scratch / "5.md", scratch / "../repository/README.md", repository / "a.md")
    ]
    assert written == [False, True, True]


@pytest.mark.usefixtures("ci_runs")
def test_no_file_is_written_while_ci_runs_when_no_scratchpad_is_named(
    refused: Callable[..., bool], scratch: Path
) -> None:
    assert refused(tool_name="Write", tool_input={"file_path": str(scratch / "5.md")})


@pytest.mark.usefixtures("ci_runs")
def test_a_refusal_names_what_the_call_does_beyond_issues(wait: Hook) -> None:
    answered = wait("hook-pre", **bash("gh issue view 5; git fetch"))["hookSpecificOutput"]
    assert answered["permissionDecisionReason"].endswith("\nRefused here: git fetch.")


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
def test_the_reminder_starts_issue_work_alone_while_ci_runs(
    wait: Hook, refused: Callable[..., bool]
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    told = wait("hook-prompt", prompt=f"{rules.CONTINUE_START}: read the state file")
    assert (told["hookSpecificOutput"]["additionalContext"], refused()) == (rules.CI_RULES, True)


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


def test_the_reminder_autopilot_asks_for_is_the_one_known_while_ci_runs() -> None:
    assert f"whose prompt reads: {rules.CONTINUE_START}: read" in rules.CONTINUE_RULES


@pytest.mark.parametrize("arguments", [(), ("other",), ("hook-pre", "more")])
def test_the_hook_names_what_it_takes(
    run_hook: Callable[..., str], arguments: tuple[str, ...]
) -> None:
    with pytest.raises(SystemExit, match="usage: ci_wait.py hook-pre"):
        run_hook("ci_wait.py", {}, *arguments)
