import json
import re
import sys
import time
from collections.abc import Iterable
from pathlib import Path
from typing import Any, NamedTuple

import github
import red_runs
import rules
import started_issues

BEGUN, COMPLETED, DELETED = "in_progress", "completed", "deleted"
ISSUE = re.compile(r"(?<![Tt]ask )(?<![\w/])#(\d+)\b")
NUMBERED = "Task #{number} · "
LABEL = re.compile(r"Task #\d+ · ")
CLOSING = "Close "
SHARED = re.compile(r"\bShared code:(.*?)(?:\.\s|\Z)", re.DOTALL | re.IGNORECASE)
NAME = re.compile(r"[\w./-]*\w")
LISTS_OF_FILES = "CMakeLists.txt"
DELAYS = (0.05, 0.2)
EMPTY = (
    "The task list is empty. Before work starts, its task is created with TaskCreate and set to"
    " in_progress with TaskUpdate."
)
CIRCLE = (
    "Among the tasks {tasks} some wait on one another, so none of them can come next. TaskUpdate"
    " adds links and takes none back: create a task of the circle again where it belongs, then"
    " delete the old one."
)
FORK = (
    "One task is worked at a time, so every open task but the first is blocked by the one before"
    " it, and here {tasks} could each come {place}. Line them up with TaskUpdate: addBlockedBy on a"
    " task that comes after another, addBlocks on one that goes in front of it. A new task goes"
    " last unless something waits for it."
)
NOT_FIRST = (
    "Work goes on under the first task of the list alone, which is #{first} ({subject}), and in"
    " progress is {begun}. With TaskUpdate, set any other task back to pending and this one to"
    " in_progress; for work that comes before it, create its task, give that one addBlocks with"
    " #{first}, and start it."
)
ONE_BEGUN = (
    "Task {begun} is in progress, and one task is worked at a time. Finish it and delete it, or set"
    " it back to pending, before task #{task} is started."
)
WAITING = (
    "Task #{task} is blocked by {waits}, which comes first. For work that cannot wait for it,"
    " create a task that blocks the first one of the list, and start that."
)
NEXT = "Next in the task list is #{first} ({subject})."
SHUT = (
    "GitHub has closed issues that open tasks still name: {stale}. Take each out of its task with"
    " TaskUpdate, and complete and delete a task that has nothing else left to do."
)
UNNUMBERED = (
    "The list the user sees shows no task's number, so every title begins with its own. Rename"
    f" {{tasks}} with TaskUpdate: the title of #{{number}} begins with '{NUMBERED}'."
)
TOO_BROAD = (
    "This task names {issues}, and a task holds one issue, which one push finishes. Give each of"
    " the others a task of its own, in front of this one when it has to be solved first, and take"
    " out an issue that is only mentioned. Two kinds of task may name more. One is a batch of"
    f" coverage gaps: each of its issues is labelled {' or '.join(red_runs.EXCEPTED)}, and the"
    " description says 'Shared code: ' and names the source files they share, at least one of them"
    f" in the tree under {', '.join(red_runs.HELD)}; a {LISTS_OF_FILES} does not count. The other"
    f" only closes issues already pushed, and its title begins with '{CLOSING.strip()}'."
)
UNFINISHED = (
    "Task #{task} is not finished: its title names {issues}, which GitHub still has open. A task is"
    " marked completed only once its issues are closed. Push the fix, wait for the run that shows"
    " it, close the issue, and complete the task then. For work that comes first meanwhile, set"
    " this task back to pending and put the other one in front of it."
)
LAST_NAMED = (
    "Task #{task} is the only open task whose title names {issues}, which GitHub still has open and"
    " a commit already names, so its title keeps the issue and the task stays in the list until the"
    " issue is closed. To move the work, create its new task first."
)
UNTOLD = "{error} Until it does, task #{task} stays as it is."
UNCHECKED = "{error} The issues that the tasks left in the list name are not checked either."
NO_SCRATCHPAD = (
    "The finished-task check cannot run: this event names no scratchpad, so guard_task.py has"
    " nowhere to record a task marked completed and cannot hold the turn open while one is left in"
    " the list. Delete each completed task yourself."
)


class Task(NamedTuple):
    subject: str
    text: str
    begun: bool
    waits: frozenset[int]
    numbered: bool


Tasks = dict[int, Task]


def read(path: Path) -> dict[str, Any] | None:
    delays = iter(DELAYS)
    while True:
        try:
            held: dict[str, Any] = json.loads(path.read_text())
            return held
        except FileNotFoundError:
            return None
        except ValueError:
            delay = next(delays, None)
            if delay is None:
                raise
        time.sleep(delay)


def made(number: int, task: dict[str, Any], held: Iterable[int]) -> Task:
    label = NUMBERED.format(number=number)
    subject = task["subject"].removeprefix(label)
    return Task(
        subject,
        f"{subject}\n{task.get('description', '')}\ntask {number}",
        task["status"] == BEGUN,
        frozenset(map(int, task.get("blockedBy", []))).intersection(held),
        task["subject"].startswith(label),
    )


def tasks_folder(data: rules.Event) -> Path:
    return Path.home() / ".claude/tasks" / str(data.get("session_id"))


def open_tasks(data: rules.Event) -> Tasks:
    held = {
        int(task["id"]): task
        for task in map(read, tasks_folder(data).glob("*.json"))
        if task is not None and task["status"] != COMPLETED
    }
    return {number: made(number, task, held) for number, task in sorted(held.items())}


def describe(ids: Iterable[object]) -> str:
    return ", ".join(f"#{each}" for each in ids)


def out_of_line(tasks: Tasks) -> str | None:
    left, place = dict(tasks), "first"
    while left:
        ready = [number for number, task in left.items() if task.waits.isdisjoint(left)]
        if not ready:
            return CIRCLE.format(tasks=describe(left))
        if len(ready) > 1:
            return FORK.format(tasks=describe(ready), place=place)
        del left[ready[0]]
        place = f"after #{ready[0]}"
    return None


def first(tasks: Tasks) -> int:
    return next(number for number, task in tasks.items() if not task.waits)


def held_back(tasks: Tasks) -> str | None:
    wrong = out_of_line(tasks) if tasks else EMPTY
    if wrong is not None:
        return wrong
    leads = first(tasks)
    begun = [number for number, task in tasks.items() if task.begun]
    if begun == [leads]:
        return None
    return NOT_FIRST.format(
        first=leads, subject=tasks[leads].subject, begun=describe(begun) or "none"
    )


def closed_issues(root: Path, tasks: Tasks) -> list[str]:
    named = {number: ISSUE.findall(task.subject) for number, task in tasks.items()}
    asked = dict.fromkeys(issue for issues in named.values() for issue in issues)
    if not asked:
        return []
    try:
        answers = started_issues.answers(root, asked)
    except github.Unanswered as error:
        return [UNCHECKED.format(error=error)]
    shut = {
        issue
        for issue, answer in answers.items()
        if answer is None or answer["state"] != started_issues.OPEN
    }
    stale = [
        f"task #{number} names {describe(gone)}"
        for number, issues in named.items()
        if (gone := [issue for issue in issues if issue in shut])
    ]
    return [SHUT.format(stale="; ".join(stale))] if stale else []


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


def is_code(path: str) -> bool:
    return path.startswith(red_runs.HELD) and not path.endswith(f"/{LISTS_OF_FILES}")


def names_shared_code(root: Path, about: str) -> bool:
    said = SHARED.search(about)
    names = tuple(f"/{name.lstrip('/')}" for name in NAME.findall(said[1])) if said else ()
    return bool(names) and any(
        f"/{path}".endswith(names)
        for path in rules.git_names(root, "ls-files", "--", *red_runs.HELD)
        if is_code(path)
    )


def cover_gaps_alone(root: Path, issues: Iterable[str]) -> bool:
    return all(
        answer is not None
        and any(label["name"] in red_runs.EXCEPTED for label in answer["labels"]["nodes"])
        for answer in started_issues.answers(root, issues).values()
    )


def too_broad(data: rules.Event, given: dict[str, Any]) -> list[str]:
    changed = {key: given[key] for key in ("subject", "description") if given.get(key)}
    if not changed or given.get("status") in (COMPLETED, DELETED):
        return []
    number = given.get("taskId")
    held = read(tasks_folder(data) / f"{number}.json") if number else None
    task = {"subject": "", "description": "", **(held or {}), **changed}
    subject, about = LABEL.sub("", task["subject"], count=1), task["description"]
    issues = dict.fromkeys(ISSUE.findall(f"{subject}\n{about}"))
    if len(issues) < 2 or subject.startswith(CLOSING):
        return []
    root = rules.project_dir(data)
    try:
        batch = names_shared_code(root, about) and cover_gaps_alone(root, issues)
    except github.Unanswered as error:
        return [str(error)]
    return [] if batch else [TOO_BROAD.format(issues=describe(issues))]


def named_elsewhere(data: rules.Event, number: int) -> set[str]:
    return {
        issue
        for other, task in open_tasks(data).items()
        if other != number
        for issue in ISSUE.findall(task.subject)
    }


def unsettled(data: rules.Event, given: dict[str, Any]) -> list[str]:
    number, status = given.get("taskId"), given.get("status")
    held = read(tasks_folder(data) / f"{number}.json") if number else None
    if held is None or held["status"] == COMPLETED:
        return []
    ends = status in (COMPLETED, DELETED)
    kept = [] if ends else ISSUE.findall(given.get("subject") or held["subject"])
    kept += [] if status == COMPLETED else named_elsewhere(data, int(held["id"]))
    asked = [issue for issue in dict.fromkeys(ISSUE.findall(held["subject"])) if issue not in kept]
    if asked and status != COMPLETED:
        begun = started_issues.last_commits(rules.project_dir(data), "HEAD")
        asked = [issue for issue in asked if issue in begun]
    if not asked:
        return []
    try:
        answers = started_issues.answers(rules.project_dir(data), asked)
    except github.Unanswered as error:
        return [UNTOLD.format(error=error, task=number)]
    left = [
        issue
        for issue, answer in answers.items()
        if answer is not None
        and answer["state"] == started_issues.OPEN
        and not started_issues.waits_for_a_person(answer, frozenset())
    ]
    reason = UNFINISHED if status == COMPLETED else LAST_NAMED
    return [reason.format(task=number, issues=describe(left))] if left else []


def out_of_turn(data: rules.Event, given: dict[str, Any]) -> list[str]:
    if given.get("status") != BEGUN:
        return []
    tasks, number = open_tasks(data), int(given["taskId"])
    begun = [other for other, task in tasks.items() if task.begun and other != number]
    waits = sorted(tasks[number].waits) if number in tasks else []
    reasons = [ONE_BEGUN.format(begun=describe(begun), task=number)] if begun else []
    if waits:
        reasons.append(WAITING.format(task=number, waits=describe(waits)))
    return reasons


def hook_pre() -> None:
    data = rules.read_input()
    given = data.get("tool_input") or {}
    if rules.from_agent(data):
        return
    reasons = [*out_of_turn(data, given), *too_broad(data, given), *unsettled(data, given)]
    if reasons:
        rules.deny(reasons, [])


def recorded(data: rules.Event, task: str, status: str) -> list[str]:
    folder = marks_folder(data)
    if folder is not None:
        mark(folder, task, status)
    if status != COMPLETED:
        return []
    told = (
        f"Task #{task} is completed. Now delete it: call TaskUpdate on #{task} with status"
        ' "deleted", so the task list shows only the work that is left.'
    )
    return [told, *([NO_SCRATCHPAD] if folder is None else [])]


def unnumbered(tasks: Tasks, asked: str | None) -> list[str]:
    left = [
        number
        for number, task in tasks.items()
        if not task.numbered and asked in (None, str(number))
    ]
    return [UNNUMBERED.format(tasks=describe(left), number=left[0])] if left else []


def after_a_deletion(data: rules.Event, tasks: Tasks) -> list[str]:
    leads = first(tasks)
    return [
        NEXT.format(first=leads, subject=tasks[leads].subject),
        *closed_issues(rules.project_dir(data), tasks),
    ]


def hook_post() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    given = data.get("tool_input") or {}
    task, status = str(given.get("taskId") or ""), given.get("status")
    told = recorded(data, task, status) if task and status else []
    created = data.get("tool_name") == "TaskCreate"
    if created or status == DELETED or given.get("subject"):
        tasks = open_tasks(data)
        told += unnumbered(tasks, None if created else task)
        wrong = out_of_line(tasks) if created or status == DELETED else None
        if wrong is not None:
            told.append(wrong)
        elif tasks and status == DELETED:
            told += after_a_deletion(data, tasks)
    if told:
        rules.emit_context("PostToolUse", told)


def hook_stop() -> None:
    data = rules.read_input()
    folder = marks_folder(data)
    if folder is None:
        print(json.dumps({"systemMessage": NO_SCRATCHPAD}))
        return
    root, ids = rules.project_dir(data), waiting(folder)
    reasons = [
        f"Task {describe(ids)} is marked completed but not deleted. Call TaskUpdate with status"
        ' "deleted" on each, then finish.'
    ] if ids else []
    notes = folder.with_name(rules.PUSH_STATE)
    text = notes.read_text(errors="replace") if notes.is_file() else ""
    left = rules.unfiled(str(notes), text)
    reasons += [left] if left is not None else []
    try:
        blocks = bool(reasons) and not red_runs.deltahdl_runs(root)
    except github.Unanswered as error:
        print(json.dumps({"systemMessage": str(error)}))
        return
    if blocks:
        print(json.dumps({"decision": "block", "reason": "\n\n".join(reasons)}))


def main() -> None:
    command = sys.argv[1:]
    if command == ["hook-pre"]:
        hook_pre()
    elif command == ["hook-post"]:
        hook_post()
    elif command == ["hook-stop"]:
        hook_stop()
    else:
        raise SystemExit("usage: guard_task.py hook-pre | hook-post | hook-stop")


if __name__ == "__main__":
    main()
