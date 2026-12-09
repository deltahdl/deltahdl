import contextlib
import io
import json
import runpy
import sys
from pathlib import Path

HOOKS = Path(__file__).resolve().parent
REPAIRABLE = HOOKS.parent
EDIT_TOOLS = {"Edit", "Write", "NotebookEdit"}


def repairs_tooling(raw):
    try:
        data = json.loads(raw)
    except ValueError:
        return False
    tool_input = data.get("tool_input") or {}
    path = tool_input.get("file_path") or tool_input.get("notebook_path") or ""
    if data.get("agent_id") or data.get("tool_name") not in EDIT_TOOLS or not path:
        return False
    return Path(path).resolve().is_relative_to(REPAIRABLE)


def failed(name, failure, raw):
    note = (f"The {name} hook failed ({failure}); every call it guards is refused until .claude/hooks/{name} is "
            "fixed, and an Edit or Write under .claude/ stays allowed so that it can be repaired.")
    output = {"hookEventName": "PreToolUse"}
    if repairs_tooling(raw):
        output["additionalContext"] = note
    else:
        output.update(permissionDecision="deny", permissionDecisionReason=note)
    return json.dumps({"hookSpecificOutput": output}) + "\n"


def run(script, arguments, raw):
    captured = io.StringIO()
    sys.stdin = io.StringIO(raw)
    sys.argv = [str(script)] + arguments
    try:
        with contextlib.redirect_stdout(captured):
            runpy.run_path(str(script), run_name="__main__")
    except SystemExit as stop:
        if stop.code not in (None, 0):
            return failed(script.name, f"exit status {stop.code}", raw)
    except BaseException as error:
        return failed(script.name, f"{type(error).__name__}: {error}", raw)
    return captured.getvalue()


def main():
    script = Path(sys.argv[1]) if Path(sys.argv[1]).is_absolute() else HOOKS / sys.argv[1]
    sys.stdout.write(run(script, sys.argv[2:], sys.stdin.read()))


if __name__ == "__main__":
    main()
