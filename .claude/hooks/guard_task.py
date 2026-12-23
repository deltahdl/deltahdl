import json
import sys
from collections.abc import Iterable
from pathlib import Path

import red_runs
import rules

COMPLETED, DELETED = "completed", "deleted"
NO_SCRATCHPAD = (
    "The finished-task check cannot run: this event names no scratchpad, so guard_task.py has"
    " nowhere to record a task marked completed and cannot hold the turn open while one is left in"
    " the list. Delete each completed task yourself."
)


def marks_folder(data: rules.Event) -> Path | None:
    scratch = rules.scratch_dir(data)
    return scratch / "finished_tasks" if scratch else None


def mark(folder: Path, task: str, status: str) -> None:
    if status in (COMPLETED, DELETED):
        folder.mkdir(parents=True, exist_ok=True)
        (folder / f"{task}.{status}").touch()
    else:
        (folder / f"{task}.{COMPLETED}").unlink(missing_ok=True)


def waiting(folder: Path) -> list[str]:
    marks = list(folder.iterdir()) if folder.is_dir() else []
    completed, deleted = (
        {path.stem for path in marks if path.suffix == f".{status}"}
        for status in (COMPLETED, DELETED)
    )
    return sorted(completed - deleted, key=lambda task: (len(task), task))


def describe(ids: Iterable[str]) -> str:
    return ", ".join("#" + i for i in ids)


def hook_post() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    tool_input = data.get("tool_input") or {}
    task = str(tool_input.get("taskId") or "")
    status = tool_input.get("status")
    if not task or not status:
        return
    folder = marks_folder(data)
    if status == COMPLETED:
        told = [
            f"Task #{task} is completed. Now delete it: call TaskUpdate on #{task} with status"
            ' "deleted", so the task list shows only the work that is left.'
        ]
        rules.emit_context("PostToolUse", told + ([NO_SCRATCHPAD] if folder is None else []))
    if folder is not None:
        mark(folder, task, status)


def hook_stop() -> None:
    data = rules.read_input()
    folder = marks_folder(data)
    if folder is None:
        print(json.dumps({"systemMessage": NO_SCRATCHPAD}))
        return
    ids = waiting(folder)
    if ids and not red_runs.running(rules.project_dir(data)):
        reason = (
            f"Task {describe(ids)} is marked completed but not deleted. Call TaskUpdate with status"
            ' "deleted" on each, then finish.'
        )
        print(json.dumps({"decision": "block", "reason": reason}))


def main() -> None:
    command = sys.argv[1:]
    if command == ["hook-post"]:
        hook_post()
    elif command == ["hook-stop"]:
        hook_stop()
    else:
        raise SystemExit("usage: guard_task.py hook-post | hook-stop")


if __name__ == "__main__":
    main()
