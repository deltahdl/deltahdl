import contextlib
import json
import time
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

import ci_wait
import red_runs
import rules

Hook = Callable[..., dict[str, Any]]
Queue = Callable[..., None]


@pytest.fixture(name="transcript")
def fixture_transcript(tmp_path: Path) -> Path:
    path = tmp_path / "transcript.jsonl"
    path.write_text(f"{json.dumps({'type': 'user', 'shown': {'type': ci_wait.QUEUE_ROW}})}\n")
    return path


@pytest.fixture(name="queue")
def fixture_queue(transcript: Path) -> Queue:
    def add(operation: str, **held: str) -> None:
        row = {"type": ci_wait.QUEUE_ROW, "operation": operation, **held}
        with transcript.open("a") as rows:
            rows.write(f"{json.dumps(row)}\n")

    return add


@pytest.fixture(name="take")
def fixture_take(transcript: Path, queue: Queue) -> Callable[[str], None]:
    def run(prompt: str) -> None:
        queue("dequeue")
        with transcript.open("a") as rows:
            for row in ({"type": "system"}, {"type": "user", "message": {"content": prompt}}):
                rows.write(f"{json.dumps(row)}\n")

    return run


@pytest.fixture(name="wait")
def fixture_wait(run_hook: Callable[..., str], repository: Path, transcript: Path) -> Hook:
    def run(mode: str, **event: Any) -> dict[str, Any]:
        place = {"cwd": str(repository), "transcript_path": str(transcript)}
        sent = {**place, "session_id": "one", **event}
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


@pytest.fixture(name="run")
def fixture_run(runs: Callable[..., None], push_nothing: Callable[[], str]) -> SimpleNamespace:
    return SimpleNamespace(
        push=push_nothing,
        begins=lambda: runs(("deltahdl.yml", None)),
        ended=lambda: runs(("deltahdl.yml", "FAILURE", ("lint",))),
    )


@pytest.mark.usefixtures("repository")
def test_a_call_goes_through_when_github_lists_no_run(refused: Callable[..., bool]) -> None:
    assert not refused()


def test_a_call_goes_through_once_the_run_has_ended(
    refused: Callable[..., bool], run: SimpleNamespace
) -> None:
    run.ended()
    assert not refused()


def test_a_call_waits_while_github_does_not_say_whether_a_run_goes(
    wait: Hook, runs: Callable[..., None]
) -> None:
    runs(down=True)
    told = wait("hook-pre", tool_name="Read")["hookSpecificOutput"]
    assert told["permissionDecisionReason"].startswith("GitHub did not say")


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize(
    "event",
    [
        {"tool_name": "TaskUpdate"},
        {"tool_name": "Agent"},
        {"tool_name": "Read", "tool_input": {"file_path": "README.md"}},
        {"tool_name": "Read", "agent_id": "a1"},
        {"tool_name": "Write", "tool_input": {"file_path": "notes.md"}},
        {"tool_name": "Bash", "tool_input": {"command": "git log --oneline -5"}},
        {"tool_name": "Bash", "tool_input": {"command": "gh issue view 5"}},
        {"tool_name": "Bash", "tool_input": {"command": "gh run view 5 --log-failed"}},
        {"tool_name": "Bash", "tool_input": {"command": "gh run watch 5; ls"}},
        {"tool_name": "Bash", "tool_input": {"command": "gh run list > runs.txt"}},
        {"tool_name": "Write", "tool_input": {"command": "gh run list"}},
        {"tool_name": "CronCreate", "tool_input": {"prompt": "Look at the run"}},
        {"tool_name": "ToolSearch", "tool_input": {"query": "select:CronList,TaskList"}},
        {"tool_name": "ToolSearch", "tool_input": {"query": "issue tracker"}},
    ],
)
def test_every_call_is_refused_while_deltahdl_yml_runs(
    refused: Callable[..., bool], event: dict[str, Any]
) -> None:
    assert refused(**event)


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize(
    "event",
    [
        {
            "tool_name": "CronCreate",
            "tool_input": {"prompt": f"{rules.CONTINUE_START}: read the state file"},
        },
        {"tool_name": "CronList"},
        {"tool_name": "CronDelete", "tool_input": {"id": "a1"}},
        {"tool_name": "ToolSearch", "tool_input": {"query": "select:CronCreate, CronList"}},
    ],
)
def test_the_reminder_is_kept_up_while_deltahdl_yml_runs(
    refused: Callable[..., bool], event: dict[str, Any]
) -> None:
    assert not refused(**event)


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize(
    "command",
    [
        "gh run list --commit 0a1b --json databaseId,workflowName,status",
        "gh run watch 5 --interval 15 --compact --exit-status",
        "gh run list\n",
    ],
)
def test_the_run_can_be_watched_while_it_goes_on(
    refused: Callable[..., bool], command: str
) -> None:
    assert not refused(tool_name="Bash", tool_input={"command": command})


@pytest.mark.usefixtures("tools_run")
def test_the_run_of_another_workflow_holds_no_call(refused: Callable[..., bool]) -> None:
    assert not refused()


@pytest.mark.usefixtures("deltahdl_runs")
def test_what_the_user_asks_for_during_a_run_is_done_until_the_turn_ends(
    wait: Hook, refused: Callable[..., bool]
) -> None:
    told = wait("hook-prompt", prompt="Show me the open issues")["hookSpecificOutput"]
    during = [refused(), refused(session_id="two")]
    wait("hook-stop")
    assert (told["additionalContext"], during, refused()) == (
        rules.CI_ASKED_RULES, [False, True], True
    )


@pytest.mark.usefixtures("deltahdl_runs")
def test_the_reminder_is_dropped_while_deltahdl_yml_runs(
    wait: Hook, refused: Callable[..., bool]
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    told = wait("hook-prompt", prompt=f"{rules.CONTINUE_START}: read the state file")
    assert (told, refused()) == ({"decision": "block", "reason": rules.CI_RULES}, True)


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize(
    "opening", ["<task-notification>", '<agent-message from="a">', '<cross-session-message id="b">']
)
def test_a_message_not_from_the_user_asks_for_nothing(
    wait: Hook, refused: Callable[..., bool], opening: str
) -> None:
    answered = wait("hook-prompt", prompt=f"{opening}\nList the issues")
    assert (answered, refused()) == ({}, True)


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize("opening", ci_wait.NOTICES)
def test_a_message_not_from_the_user_leaves_what_the_user_asked_for_open_until_the_turn_ends(
    wait: Hook, refused: Callable[..., bool], opening: str
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    answered = wait("hook-prompt", prompt=f"{opening} An agent finished")
    during = refused()
    wait("hook-stop")
    assert (answered, during, refused()) == ({}, False, True)


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize("ahead", [[], ["<task-notification> An agent finished"]])
def test_a_message_sent_during_a_turn_is_done_in_the_turn_it_starts(
    wait: Hook,
    refused: Callable[..., bool],
    queue: Queue,
    take: Callable[[str], None],
    ahead: list[str],
) -> None:
    found = []
    for prompt in [*ahead, "Show me the open issues"]:
        wait("hook-prompt", prompt=prompt)
        queue("enqueue", content=prompt)
    for prompt in [*ahead, "Show me the open issues"]:
        wait("hook-stop")
        take(prompt)
        found.append(refused())
    wait("hook-stop")
    assert (any(found), refused()) == (False, True)


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize(
    "queued",
    [
        [],
        ["/autopilot stop"],
        ["Show me the open issues"],
        ["/autopilot stop", "Show me the open issues"],
    ],
)
def test_a_command_sent_during_a_turn_leaves_only_the_messages_behind_it_waiting(
    wait: Hook,
    refused: Callable[..., bool],
    queue: Queue,
    take: Callable[[str], None],
    queued: list[str],
) -> None:
    for prompt in queued:
        queue("enqueue", content=prompt)
    take("<command-message>autopilot</command-message>")
    wait("hook-prompt", prompt="/autopilot stop")
    wait("hook-stop")
    assert refused() == ("Show me the open issues" not in queued)


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_message_the_running_turn_took_in_is_done_when_that_turn_ends(
    wait: Hook, refused: Callable[..., bool], queue: Queue
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    queue("enqueue", content="Show me the open issues")
    queue("remove", content="Show me the open issues", reason="absorbed_mid_turn")
    wait("hook-stop")
    assert refused()


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_message_queued_without_its_text_is_done_in_the_turn_it_starts(
    wait: Hook, refused: Callable[..., bool], queue: Queue, take: Callable[[str], None]
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    queue("enqueue")
    wait("hook-stop")
    take("Show me the open issues")
    during = refused()
    wait("hook-stop")
    assert (during, refused()) == (False, True)


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize(("ahead", "expected"), [([], True), (["List the tests"], False)])
def test_a_message_queued_without_its_text_is_told_from_the_others_when_a_turn_takes_it_in(
    wait: Hook, refused: Callable[..., bool], queue: Queue, ahead: list[str], expected: bool
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    for prompt in ahead:
        queue("enqueue", content=prompt)
    queue("enqueue")
    queue("remove", content="Show me the open issues", reason="absorbed_mid_turn")
    wait("hook-stop")
    assert refused() == expected


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_message_taken_in_by_its_text_leaves_one_without_text_waiting(
    wait: Hook, refused: Callable[..., bool], queue: Queue
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    queue("enqueue")
    queue("enqueue", content="<task-notification> An agent finished")
    queue("remove", content="<task-notification> An agent finished", reason="absorbed_mid_turn")
    wait("hook-stop")
    assert not refused()


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_command_queued_without_its_text_is_not_left_waiting(
    wait: Hook, refused: Callable[..., bool], queue: Queue, take: Callable[[str], None]
) -> None:
    wait("hook-prompt", prompt="/autopilot stop")
    queue("enqueue")
    take("<command-message>autopilot</command-message>")
    wait("hook-stop")
    assert refused()


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_message_taken_in_that_was_never_queued_is_reported(wait: Hook, queue: Queue) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    queue("remove", content="Show me the open issues", reason="absorbed_mid_turn")
    with pytest.raises(ValueError, match="not in list"):
        wait("hook-stop")


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_message_the_user_takes_back_keeps_nothing_open(
    wait: Hook, refused: Callable[..., bool], queue: Queue
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    queue("enqueue", content="Show me the open issues")
    queue("popAll", content="Show me the open issues")
    wait("hook-stop")
    assert refused()


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize("prompt", ["<task-notification> An agent finished", rules.CONTINUE_START])
def test_a_waiting_message_not_from_the_user_keeps_nothing_open(
    wait: Hook, refused: Callable[..., bool], queue: Queue, prompt: str
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    queue("enqueue", content=prompt)
    wait("hook-stop")
    assert refused()


@pytest.mark.usefixtures("deltahdl_runs")
def test_the_end_of_another_sessions_turn_leaves_what_the_user_asked_for_open(
    wait: Hook, refused: Callable[..., bool]
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    wait("hook-stop", session_id="two")
    assert not refused()


@pytest.mark.usefixtures("deltahdl_runs")
def test_a_queue_row_of_a_kind_not_known_is_reported(wait: Hook, queue: Queue) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    queue("shuffle")
    with pytest.raises(RuntimeError, match="queue operation 'shuffle' is not known"):
        wait("hook-stop")


@pytest.mark.usefixtures("deltahdl_runs")
def test_what_the_user_asked_for_ends_with_the_turn_though_the_queue_cannot_be_read(
    wait: Hook, refused: Callable[..., bool], queue: Queue
) -> None:
    wait("hook-prompt", prompt="Show me the open issues")
    queue("shuffle")
    with contextlib.suppress(RuntimeError):
        wait("hook-stop")
    assert refused()


@pytest.mark.parametrize("ahead", [[], ["<task-notification> A watch has ended"]])
def test_what_the_user_asks_for_is_done_though_the_run_begins_after_they_did(
    wait: Hook, refused: Callable[..., bool], run: SimpleNamespace, ahead: list[str]
) -> None:
    told = wait("hook-prompt", prompt="Show me the open issues")
    for prompt in ahead:
        wait("hook-prompt", prompt=prompt)
    run.begins()
    during = refused()
    wait("hook-stop")
    assert (told, during, refused()) == ({}, False, True)


@pytest.mark.parametrize("prompt", ["<task-notification> A watch has ended", rules.CONTINUE_START])
def test_a_message_not_from_the_user_asks_for_nothing_before_a_run_begins(
    wait: Hook, refused: Callable[..., bool], run: SimpleNamespace, prompt: str
) -> None:
    answered = wait("hook-prompt", prompt=prompt)
    run.begins()
    assert (answered, refused()) == ({}, True)


@pytest.mark.parametrize("before", [("ended",), ("begins",), ()])
def test_a_run_that_a_push_of_the_users_own_turn_starts_ends_that_turn(
    wait: Hook, refused: Callable[..., bool], run: SimpleNamespace, before: tuple[str, ...]
) -> None:
    for step in before:
        getattr(run, step)()
    wait("hook-prompt", prompt="Mend it and push")
    run.push()
    run.begins()
    assert refused()


def test_a_push_made_while_the_run_goes_on_leaves_what_the_user_asked_for_open(
    wait: Hook, refused: Callable[..., bool], run: SimpleNamespace
) -> None:
    run.push()
    run.begins()
    wait("hook-prompt", prompt="Change a hook and push it")
    run.push()
    assert not refused()


def test_a_message_sent_before_a_push_and_taken_up_after_it_is_done(
    wait: Hook,
    refused: Callable[..., bool],
    queue: Queue,
    take: Callable[[str], None],
    run: SimpleNamespace,
) -> None:
    run.ended()
    wait("hook-prompt", prompt="Show me the open issues")
    queue("enqueue", content="Show me the open issues")
    run.push()
    run.begins()
    found = [refused()]
    wait("hook-stop")
    take("Show me the open issues")
    found.append(refused())
    wait("hook-stop")
    assert [*found, refused()] == [True, False, True]


def test_a_record_that_names_no_push_opens_nothing(
    refused: Callable[..., bool], repository: Path, run: SimpleNamespace
) -> None:
    ci_wait.asked_path(repository).write_text("one")
    run.begins()
    assert refused()


@pytest.mark.parametrize("prompt", ["Show me the open issues", rules.CONTINUE_START])
def test_a_prompt_sent_with_every_run_ended_is_told_nothing(
    wait: Hook, run: SimpleNamespace, prompt: str
) -> None:
    run.ended()
    assert not wait("hook-prompt", prompt=prompt)


@pytest.mark.usefixtures("tools_run")
def test_a_prompt_sent_while_another_workflow_runs_is_told_nothing(wait: Hook) -> None:
    assert not wait("hook-prompt", prompt="Show me the open issues")


def test_what_the_user_asks_for_is_done_though_github_does_not_answer(
    wait: Hook, runs: Callable[..., None]
) -> None:
    runs(down=True)
    told = wait("hook-prompt", prompt="Show me the open issues")["hookSpecificOutput"]
    answered = wait("hook-pre", tool_name="Read")
    assert (told["additionalContext"][:18], answered) == ("GitHub did not say", {})


@pytest.mark.parametrize(
    ("sent", "told"),
    [
        (("git push origin main", 0), True),
        (("git commit -m a && git -C . push", 0), True),
        (("git push origin main", red_runs.STARTING_SECONDS), False),
        (("git status", 0), False),
    ],
)
def test_a_push_that_went_out_is_followed_by_the_watch_of_its_runs(
    wait: Hook, run: SimpleNamespace, monkeypatch: pytest.MonkeyPatch,
    sent: tuple[str, int], told: bool,
) -> None:
    command, seconds = sent
    sha, now = run.push(), time.time()
    monkeypatch.setattr(time, "time", lambda: now + seconds)
    said = wait("hook-post", tool_name="Bash", tool_input={"command": command})
    expected = {
        "hookEventName": "PostToolUse", "additionalContext": rules.WATCH_RULES.format(sha=sha)
    }
    assert said == ({"hookSpecificOutput": expected} if told else {})


@pytest.mark.parametrize(
    ("command", "again"),
    [
        ("gh run rerun 5 --failed", True),
        ("gh workflow run deltahdl.yml", True),
        ("gh run list", True),
        ("gh issue list", False),
    ],
)
def test_github_is_asked_again_after_a_command_about_runs(
    wait: Hook, run: SimpleNamespace, repository: Path, command: str, again: bool
) -> None:
    run.ended()
    red_runs.seen(repository)
    wait("hook-post", tool_name="Bash", tool_input={"command": command})
    assert (repository / ".git" / red_runs.KEPT).is_file() is not again


def test_the_reminder_autopilot_asks_for_is_the_one_that_is_dropped() -> None:
    assert f"whose prompt reads: {rules.CONTINUE_START}: read" in rules.CONTINUE_RULES


@pytest.mark.parametrize("arguments", [(), ("other",), ("hook-pre", "more")])
def test_the_hook_names_what_it_takes(
    run_hook: Callable[..., str], arguments: tuple[str, ...]
) -> None:
    with pytest.raises(SystemExit, match="usage: ci_wait.py hook-pre"):
        run_hook("ci_wait.py", {}, *arguments)
