import fcntl
import json
import sys
from pathlib import Path

import red_runs
import rules

LOCK = "judge_run.lock"
ASKED = "judge_run.asked"
NOTICES = ("<task-notification>", "<agent-message", "<cross-session")


def running(root: Path) -> bool:
    try:
        held = red_runs.record_path(root).with_name(LOCK).open()
    except FileNotFoundError:
        return False
    with held:
        try:
            fcntl.flock(held, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
    return False


def asked_path(root: Path) -> Path:
    return red_runs.record_path(root).with_name(ASKED)


def asked(root: Path, session: str) -> bool:
    place = asked_path(root)
    return place.is_file() and place.read_text() == session


def hook_pre(root: Path, data: rules.Event) -> None:
    if running(root) and not asked(root, str(data.get("session_id"))):
        rules.deny([rules.CI_RULES], [])


def hook_prompt(root: Path, data: rules.Event) -> None:
    watched = running(root)
    prompt = str(data.get("prompt")).lstrip()
    if watched and prompt.startswith(NOTICES):
        return
    place = asked_path(root)
    place.unlink(missing_ok=True)
    if not watched:
        return
    if prompt.startswith(rules.CONTINUE_START):
        print(json.dumps({"decision": "block", "reason": rules.CI_RULES}))
        return
    place.write_text(str(data.get("session_id")))
    rules.emit_context("UserPromptSubmit", [rules.CI_ASKED_RULES])


def hook_stop(root: Path, _: rules.Event) -> None:
    asked_path(root).unlink(missing_ok=True)


HOOKS = {"hook-pre": hook_pre, "hook-prompt": hook_prompt, "hook-stop": hook_stop}


def main() -> None:
    command = sys.argv[1:]
    if len(command) != 1 or command[0] not in HOOKS:
        raise SystemExit(f"usage: ci_wait.py {' | '.join(HOOKS)}")
    data = rules.read_input()
    HOOKS[command[0]](rules.project_dir(data), data)


if __name__ == "__main__":
    main()
