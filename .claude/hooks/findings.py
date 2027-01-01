import re
import sys
from collections.abc import Iterable
from pathlib import Path

import citations
import guard_task
import rules
import started_issues

FILED = "findings.txt"
CREATES = re.compile(r"\bgh\s+issue\s+create\b")
FILED_AT = re.compile(r"https://github\.com/([\w.-]+/[\w.-]+)/issues/(\d+)\b")
REPOSITORY = re.compile(r"([^/:\s]+/[^/:\s]+?)(?:\.git)?/?\s*$")
NUMBER = re.compile(r"\b\d+\b")
TOLD = (
    "{issues} is filed. A problem found along the way is solved in the push of the work it was"
    " found in: name it now in the title of the task in progress, with TaskUpdate, and give it"
    " commits of its own with its Refs line and a test for each case."
    " .claude/hooks/whole_task.py refuses the push of a change of deltahdl until then. An issue"
    " only a person can decide is labelled so and waits, and one the user asked for is no finding:"
    " it gets a task of its own."
)
UNKNOWN = (
    "{issues} is filed, and this event names no scratchpad to record it in, so no hook will ask for"
    " it before the push. Name it in the title of the task in progress yourself."
)


def own_repository(root: Path) -> str:
    found = REPOSITORY.search(rules.git(root, "remote", "get-url", "origin"))
    return found[1] if found else ""


def filed_by(command: str, output: str, repository: str) -> list[str]:
    if not CREATES.search(command):
        return []
    there = set(NUMBER.findall(command))
    return list(dict.fromkeys(
        number
        for where, number in FILED_AT.findall(output)
        if where == repository and number not in there
    ))


def recorded(scratch: Path) -> list[str]:
    path = scratch / FILED
    return path.read_text().split() if path.is_file() else []


def unsolved(
    root: Path, scratch: Path | None, tasks: Iterable[guard_task.Task], skipped: frozenset[str]
) -> list[str]:
    named = {issue for task in tasks for issue in guard_task.ISSUE.findall(task.subject)}
    asked = [issue for issue in (recorded(scratch) if scratch else []) if issue not in named]
    return [
        issue
        for issue, answer in (started_issues.answers(root, asked) if asked else {}).items()
        if answer is not None
        and answer["state"] == started_issues.OPEN
        and not started_issues.waits_for_a_person(answer, skipped)
    ]


def hook_record() -> None:
    data = rules.read_input()
    command = str((data.get("tool_input") or {}).get("command") or "")
    if rules.from_agent(data) or not CREATES.search(command):
        return
    repository = own_repository(rules.project_dir(data))
    fresh = filed_by(command, citations.output_of(data), repository)
    if not fresh:
        return
    scratch = rules.scratch_dir(data)
    if scratch is not None:
        with (scratch / FILED).open("a") as filed:
            filed.writelines(f"{issue}\n" for issue in fresh)
    told = TOLD if scratch is not None else UNKNOWN
    rules.emit_context("PostToolUse", [told.format(issues=guard_task.describe(fresh))])


if __name__ == "__main__":
    {"hook-record": hook_record}[sys.argv[1]]()
