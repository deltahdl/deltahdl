import json
import sys

import rules


def pending_path(data):
    scratch = rules.scratch_dir(data)
    return scratch / "tasks_completed_not_deleted.json" if scratch else None


def load(path):
    if path is None or not path.is_file():
        return []
    try:
        return list(json.loads(path.read_text()))
    except ValueError:
        return []


def save(path, ids):
    if path is None:
        return
    if ids:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(sorted(set(ids))))
    else:
        path.unlink(missing_ok=True)


def describe(ids):
    return ", ".join("#" + i for i in ids)


def hook_post():
    data = rules.read_input()
    if rules.from_agent(data):
        return
    tool_input = data.get("tool_input") or {}
    task = str(tool_input.get("taskId") or "")
    status = tool_input.get("status")
    if not task or status not in ("completed", "deleted"):
        return
    path = pending_path(data)
    ids = [i for i in load(path) if i != task]
    if status == "completed":
        ids.append(task)
        rules.emit_context(
            "PostToolUse",
            [f'Task #{task} is completed. Now delete it: call TaskUpdate on #{task} with status "deleted", '
             "so the task list shows only the work that is left."],
        )
    save(path, ids)


def hook_stop():
    data = rules.read_input()
    ids = load(pending_path(data))
    if ids:
        reason = (
            f"Task {describe(ids)} is marked completed but not deleted. Call TaskUpdate with status "
            '"deleted" on each, then finish.'
        )
        print(json.dumps({"decision": "block", "reason": reason}))


def main():
    command = sys.argv[1:]
    if command == ["hook-post"]:
        hook_post()
    elif command == ["hook-stop"]:
        hook_stop()
    else:
        raise SystemExit("usage: guard_task.py hook-post | hook-stop")


if __name__ == "__main__":
    main()
