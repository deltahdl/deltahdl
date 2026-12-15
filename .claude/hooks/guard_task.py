import json
import sys
from collections.abc import Iterable
from pathlib import Path

import rules

NO_SCRATCHPAD = (
    "The finished-task check cannot run: this event names no scratchpad, so guard_task.py has"
    " nowhere to record a task marked completed and cannot hold the turn open while one is left in"
    " the list. Delete each completed task yourself."
)


def pending_path(data: rules.Event) -> Path | None:
    scratch = rules.scratch_dir(data)
    return scratch / "tasks_completed_not_deleted.json" if scratch else None


def load(path: Path) -> list[str]:
    if not path.is_file():
        return []
    return list(json.loads(path.read_text()))


def save(path: Path, ids: Iterable[str]) -> None:
    if ids:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(sorted(set(ids))))
    else:
        path.unlink(missing_ok=True)


def describe(ids: Iterable[str]) -> str:
    return ", ".join("#" + i for i in ids)


def hook_post() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    tool_input = data.get("tool_input") or {}
    task = str(tool_input.get("taskId") or "")
    status = tool_input.get("status")
    if not task or status not in ("completed", "deleted"):
        return
    path = pending_path(data)
    if status == "completed":
        told = [
            f"Task #{task} is completed. Now delete it: call TaskUpdate on #{task} with status"
            ' "deleted", so the task list shows only the work that is left.'
        ]
        rules.emit_context("PostToolUse", told + ([NO_SCRATCHPAD] if path is None else []))
    if path is not None:
        save(path, [i for i in load(path) if i != task] + ([task] if status == "completed" else []))


def hook_stop() -> None:
    data = rules.read_input()
    path = pending_path(data)
    if path is None:
        print(json.dumps({"systemMessage": NO_SCRATCHPAD}))
        return
    ids = load(path)
    if ids:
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
