import json
import sys
from pathlib import Path
from typing import Any

import red_runs
import rules
import watch_push

ASKED = "deltahdl_run.asked"
QUEUE_ROW = "queue-operation"
COMMAND_START = "<command-"
NOTICES = ("<task-notification>", "<agent-message", "<cross-session")
SCHEDULE_TOOLS = {"CronCreate", "CronDelete", "CronList"}


def asked_path(root: Path) -> Path:
    return red_runs.record_path(root).with_name(ASKED)


def record(root: Path, session: str) -> None:
    newest = "".join(watch_push.pushes(root)[:1])
    asked_path(root).write_text(f"{session}\n{newest}")


def recorded(root: Path, session: str) -> str | None:
    place = asked_path(root)
    owner, _, newest = place.read_text().partition("\n") if place.is_file() else ("", "", "")
    return newest if owner == session else None


def asked(root: Path, session: str) -> bool:
    newest = recorded(root, session)
    if newest is None:
        return False
    made = watch_push.pushes(root)
    later = made[:made.index(newest)] if newest in made else made
    return (watch_push.next_judged(root) or "".join(made[:1])) not in later


def from_user(prompt: str | None) -> bool:
    return prompt is None or not prompt.lstrip().startswith((*NOTICES, rules.CONTINUE_START))


def queued_unrecorded(started: dict[str, Any], waiting: list[str | None]) -> bool:
    is_command = str(started["message"]["content"]).startswith(COMMAND_START)
    return is_command and not any(
        prompt is None or prompt.startswith("/") for prompt in waiting[:1]
    )


def waiting_prompts(transcript: Path) -> list[str | None]:
    waiting: list[str | None] = []
    taken = 0
    with transcript.open(encoding="utf-8") as rows:
        for row in (json.loads(line) for line in rows if taken or f'"{QUEUE_ROW}"' in line):
            if taken and row["type"] == "user":
                for _ in range(taken - queued_unrecorded(row, waiting)):
                    waiting.pop(0)
                taken = 0
            if row["type"] != QUEUE_ROW:
                continue
            if row["operation"] == "enqueue":
                waiting.append(row.get("content"))
            elif row["operation"] == "remove":
                waiting.remove(row["content"] if row["content"] in waiting else None)
            elif row["operation"] == "dequeue":
                taken += 1
            elif row["operation"] == "popAll":
                waiting.clear()
            else:
                raise RuntimeError(f"queue operation {row['operation']!r} is not known")
    return waiting


def keeps_reminder(data: rules.Event) -> bool:
    tool, given = data.get("tool_name"), data.get("tool_input") or {}
    if tool == "CronCreate":
        return str(given.get("prompt")).startswith(rules.CONTINUE_START)
    if tool == "ToolSearch":
        wanted = str(given.get("query")).removeprefix("select:").split(",")
        return {name.strip() for name in wanted} <= SCHEDULE_TOOLS
    return tool in SCHEDULE_TOOLS


def hook_pre(root: Path, data: rules.Event) -> None:
    if keeps_reminder(data):
        return
    if red_runs.deltahdl_runs(root) and not asked(root, str(data.get("session_id"))):
        rules.deny([rules.CI_RULES], [])


def hook_prompt(root: Path, data: rules.Event) -> None:
    prompt = str(data.get("prompt")).lstrip()
    if prompt.startswith(NOTICES):
        return
    runs = red_runs.deltahdl_runs(root)
    if prompt.startswith(rules.CONTINUE_START):
        asked_path(root).unlink(missing_ok=True)
        if runs:
            print(json.dumps({"decision": "block", "reason": rules.CI_RULES}))
        return
    record(root, str(data.get("session_id")))
    if runs:
        rules.emit_context("UserPromptSubmit", [rules.CI_ASKED_RULES])
    elif not red_runs.running(root) and watch_push.next_judged(root) is not None:
        rules.emit_context("UserPromptSubmit", [rules.CI_UNWATCHED_RULES])


def hook_stop(root: Path, data: rules.Event) -> None:
    session = str(data.get("session_id"))
    if recorded(root, session) is None:
        return
    waits = False
    try:
        waits = any(map(from_user, waiting_prompts(Path(data["transcript_path"]))))
    finally:
        if waits:
            record(root, session)
        else:
            asked_path(root).unlink()


HOOKS = {"hook-pre": hook_pre, "hook-prompt": hook_prompt, "hook-stop": hook_stop}


def main() -> None:
    command = sys.argv[1:]
    if len(command) != 1 or command[0] not in HOOKS:
        raise SystemExit(f"usage: ci_wait.py {' | '.join(HOOKS)}")
    data = rules.read_input()
    HOOKS[command[0]](rules.project_dir(data), data)


if __name__ == "__main__":
    main()
