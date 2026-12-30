import json
import re
import sys
from pathlib import Path
from typing import Any

import github
import red_runs
import rules

ASKED = "deltahdl_run.asked"
QUEUE_ROW = "queue-operation"
COMMAND_START = "<command-"
NOTICES = ("<task-notification>", "<agent-message", "<cross-session")
SCHEDULE_TOOLS = {"CronCreate", "CronDelete", "CronList"}
WATCHING = re.compile(r"gh run (?:list|watch)(?: [\w.,:/=-]+)*")
ABOUT_RUNS = re.compile(r"\bgh +(?:run|workflow)\b")
PUSHING = re.compile(r"\bgit\b[^\n;&|]*\bpush\b")


def asked_path(root: Path) -> Path:
    return red_runs.git_folder(root) / ASKED


def record(root: Path, session: str) -> None:
    newest = "".join(red_runs.pushes(root)[:1])
    asked_path(root).write_text(f"{session}\n{newest}")


def recorded(root: Path, session: str) -> str | None:
    place = asked_path(root)
    owner, _, newest = place.read_text().partition("\n") if place.is_file() else ("", "", "")
    return newest if owner == session else None


def pushed_since(root: Path, newest: str) -> list[str]:
    made = red_runs.pushes(root)
    return made[:made.index(newest)] if newest in made else made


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


def watches(data: rules.Event) -> bool:
    command = str((data.get("tool_input") or {}).get("command"))
    return data.get("tool_name") == "Bash" and WATCHING.fullmatch(command.strip()) is not None


def hook_pre(root: Path, data: rules.Event) -> None:
    if keeps_reminder(data) or watches(data):
        return
    newest = recorded(root, str(data.get("session_id")))
    later = pushed_since(root, newest) if newest is not None else []
    if newest is not None and not later:
        return
    try:
        going = red_runs.seen(root).going
    except github.Unanswered as error:
        rules.deny([str(error)], [])
        return
    if any(newest is None or run.sha in later for run in going):
        rules.deny([rules.CI_RULES], [])


def hook_prompt(root: Path, data: rules.Event) -> None:
    prompt = str(data.get("prompt")).lstrip()
    if prompt.startswith(NOTICES):
        return
    reminds = prompt.startswith(rules.CONTINUE_START)
    if reminds:
        asked_path(root).unlink(missing_ok=True)
    else:
        record(root, str(data.get("session_id")))
    try:
        runs = red_runs.deltahdl_runs(root)
    except github.Unanswered as error:
        rules.emit_context("UserPromptSubmit", [str(error)])
        return
    if runs and reminds:
        print(json.dumps({"decision": "block", "reason": rules.CI_RULES}))
    elif runs:
        rules.emit_context("UserPromptSubmit", [rules.CI_ASKED_RULES])


def hook_post(root: Path, data: rules.Event) -> None:
    command = str((data.get("tool_input") or {}).get("command"))
    if ABOUT_RUNS.search(command):
        red_runs.forget(root)
    if PUSHING.search(command) and not red_runs.pushed_long_ago(root):
        newest = red_runs.pushes(root)[0]
        rules.emit_context("PostToolUse", [rules.WATCH_RULES.format(sha=newest)])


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


HOOKS = {
    "hook-pre": hook_pre,
    "hook-post": hook_post,
    "hook-prompt": hook_prompt,
    "hook-stop": hook_stop,
}


def main() -> None:
    command = sys.argv[1:]
    if len(command) != 1 or command[0] not in HOOKS:
        raise SystemExit(f"usage: ci_wait.py {' | '.join(HOOKS)}")
    data = rules.read_input()
    HOOKS[command[0]](rules.project_dir(data), data)


if __name__ == "__main__":
    main()
