import contextlib
import io
import json
import runpy
import sys
from collections.abc import Iterable
from pathlib import Path
from types import TracebackType
from typing import Self

HOOKS = Path(__file__).resolve().parent
REPAIRABLE = HOOKS.parent
EDIT_TOOLS = {"Edit", "Write", "NotebookEdit"}


def repairs_tooling(raw: str) -> bool:
    try:
        data = json.loads(raw)
    except ValueError:
        return False
    tool_input = data.get("tool_input") or {}
    path = tool_input.get("file_path") or tool_input.get("notebook_path") or ""
    if data.get("agent_id") or data.get("tool_name") not in EDIT_TOOLS or not path:
        return False
    return Path(path).resolve().is_relative_to(REPAIRABLE)


def failed(name: str, failure: str, raw: str) -> str:
    note = (
        f"The {name} hook failed ({failure}); every call it guards is refused until"
        f" .claude/hooks/{name} is fixed, and an Edit or Write under .claude/ stays allowed so that"
        " it can be repaired."
    )
    output = {"hookEventName": "PreToolUse"}
    if repairs_tooling(raw):
        output["additionalContext"] = note
    else:
        output.update(permissionDecision="deny", permissionDecisionReason=note)
    return json.dumps({"hookSpecificOutput": output}) + "\n"


class Outcome:
    def __init__(self) -> None:
        self.failure: str | None = None

    def __enter__(self) -> Self:
        return self

    def __exit__(
        self, _: type[BaseException] | None, error: BaseException | None, __: TracebackType | None
    ) -> bool:
        if isinstance(error, SystemExit):
            self.failure = None if error.code in (None, 0) else f"exit status {error.code}"
        elif error is not None:
            self.failure = f"{type(error).__name__}: {error}"
        return True


def run(script: Path, arguments: Iterable[str], raw: str) -> str:
    captured, outcome = io.StringIO(), Outcome()
    sys.stdin = io.StringIO(raw)
    sys.argv = [str(script), *arguments]
    with outcome, contextlib.redirect_stdout(captured):
        runpy.run_path(str(script), run_name="__main__")
    return (
        captured.getvalue()
        if outcome.failure is None
        else failed(script.name, outcome.failure, raw)
    )


def main() -> None:
    script = Path(sys.argv[1]) if Path(sys.argv[1]).is_absolute() else HOOKS / sys.argv[1]
    sys.stdout.write(run(script, sys.argv[2:], sys.stdin.read()))


if __name__ == "__main__":
    main()
