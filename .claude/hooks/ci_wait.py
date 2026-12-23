import sys
from pathlib import Path

import guard_agent
import red_runs
import rules

ASKED = "judge_run.asked"
NOTICES = ("<task-notification>", "<agent-message", "<cross-session")
ISSUE_TOOLS = {"Agent", "Glob", "Grep", "Read", "ToolSearch", "WebFetch"}
NOTE_TOOLS = {"Edit", "Write"}
ISSUE_COMMANDS = {
    "gh issue close",
    "gh issue comment",
    "gh issue create",
    "gh issue edit",
    "gh issue reopen",
    "gh label create",
    "lrm.py related",
}


def asked_path(root: Path) -> Path:
    return red_runs.record_path(root).with_name(ASKED)


def asked(root: Path, session: str) -> bool:
    place = asked_path(root)
    return place.is_file() and place.read_text() == session


def in_scratchpad(data: rules.Event, path: str) -> bool:
    scratch = rules.scratch_dir(data)
    return scratch is not None and Path(path).resolve().is_relative_to(scratch.resolve())


def beyond_issues(data: rules.Event) -> list[str]:
    tool, tool_input = str(data.get("tool_name")), data.get("tool_input") or {}
    if tool == "Bash":
        found = guard_agent.bash_problems(str(tool_input.get("command")))
        return [problem for problem in found if problem not in ISSUE_COMMANDS]
    if tool in NOTE_TOOLS:
        path = str(tool_input.get("file_path"))
        return [] if in_scratchpad(data, path) else [f"{tool} of {path}, outside the scratchpad"]
    return [] if tool in ISSUE_TOOLS else [tool]


def hook_pre(root: Path, data: rules.Event) -> None:
    if not red_runs.running(root) or asked(root, str(data.get("session_id"))):
        return
    found = beyond_issues(data)
    if found:
        rules.deny([rules.CI_RULES, f"Refused here: {'; '.join(found)}."], [])


def hook_prompt(root: Path, data: rules.Event) -> None:
    watched = red_runs.running(root)
    prompt = str(data.get("prompt")).lstrip()
    if watched and prompt.startswith(NOTICES):
        return
    place = asked_path(root)
    place.unlink(missing_ok=True)
    if not watched:
        return
    if prompt.startswith(rules.CONTINUE_START):
        rules.emit_context("UserPromptSubmit", [rules.CI_RULES])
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
