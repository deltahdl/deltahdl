import json
import sys
from pathlib import Path

import red_runs
import rules

ASKED = "deltahdl_run.asked"
QUEUE_ROW = "queue-operation"
NOTICES = ("<task-notification>", "<agent-message", "<cross-session")


def asked_path(root: Path) -> Path:
    return red_runs.record_path(root).with_name(ASKED)


def asked(root: Path, session: str) -> bool:
    place = asked_path(root)
    return place.is_file() and place.read_text() == session


def from_user(prompt: str) -> bool:
    return not prompt.lstrip().startswith((*NOTICES, rules.CONTINUE_START))


def waiting_prompts(transcript: Path) -> list[str]:
    waiting: list[str] = []
    with transcript.open(encoding="utf-8") as rows:
        for row in (json.loads(line) for line in rows if f'"{QUEUE_ROW}"' in line):
            if row["type"] != QUEUE_ROW:
                continue
            if row["operation"] == "enqueue":
                waiting.append(row["content"])
            elif row["operation"] == "remove":
                waiting.remove(row["content"])
            elif row["operation"] == "dequeue":
                waiting.pop(0)
            elif row["operation"] == "popAll":
                waiting.clear()
            else:
                raise RuntimeError(f"queue operation {row['operation']!r} is not known")
    return waiting


def hook_pre(root: Path, data: rules.Event) -> None:
    if red_runs.deltahdl_runs(root) and not asked(root, str(data.get("session_id"))):
        rules.deny([rules.CI_RULES], [])


def hook_prompt(root: Path, data: rules.Event) -> None:
    runs = red_runs.deltahdl_runs(root)
    prompt = str(data.get("prompt")).lstrip()
    if runs and prompt.startswith(NOTICES):
        return
    place = asked_path(root)
    place.unlink(missing_ok=True)
    if not runs:
        return
    if prompt.startswith(rules.CONTINUE_START):
        print(json.dumps({"decision": "block", "reason": rules.CI_RULES}))
        return
    place.write_text(str(data.get("session_id")))
    rules.emit_context("UserPromptSubmit", [rules.CI_ASKED_RULES])


def hook_stop(root: Path, data: rules.Event) -> None:
    if not asked(root, str(data.get("session_id"))):
        return
    if not any(map(from_user, waiting_prompts(Path(data["transcript_path"])))):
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
