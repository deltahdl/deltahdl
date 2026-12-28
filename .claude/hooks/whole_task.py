import re
from collections.abc import Iterable
from pathlib import Path
from typing import NamedTuple

import autopilot
import commit_files
import design_tests
import guard_bash
import guard_task
import red_runs
import rules
import started_issues

CASE = re.compile(r"^ *[-*] \[ \] (.+(?:\n(?! *(?:[-*] |#|$)).+)*)", re.MULTILINE)
TEST = re.compile(r"\b[A-Z]\w*\.(?!DISABLED_)([A-Z]\w*)")
FIELDS = f"body {started_issues.FIELDS}"
CASE_LENGTH = 90
HALF = (
    "One push finishes the whole task in progress, #{number} ({subject}), and this one does not:"
)
UNNAMED = "No commit of it that changes deltahdl has a Refs line for these open issues of the task:"
BLOCKED = (
    "These open issues block the task, and each is solved first, in a task in front of this one and"
    " a push of its own (put the work done here aside meanwhile):"
)
UNTESTED = (
    "These cases, still unticked in the bodies of those issues, name no test that is in the pushed"
    " tree under its plain name (write Suite.Name beside each case once its test is committed):"
)
LOOSE = "These changes of deltahdl are not committed:"
BEHIND = "These commits of the task stand after the one it sends:"
STRAY = "These commits name issues, and none that is open in the task:"
APART = (
    "The issues of task #{number} ({subject}) were to share source files, and the commits this push"
    " sends for them fall into groups that change no file in common: {groups}. The push is not"
    " refused: tell the user, and give each such group a task and a push of its own from now on."
)
WHOLE = (
    "Finish what is missing, commit it, and push the task once. Its issues are those its subject"
    " and description name; TaskUpdate takes out one that is only mentioned there. The fixes of a"
    " failing run still go out alone."
)


class Issues(NamedTuple):
    bodies: dict[str, str]
    blockers: list[str]


def issues_of(root: Path, text: str, skipped: frozenset[str]) -> Issues:
    asked = dict.fromkeys(guard_task.ISSUE.findall(text))
    found = {
        number: answer
        for number, answer in (
            started_issues.answers(root, asked, FIELDS) if asked else {}
        ).items()
        if answer is not None
        and answer["state"] == started_issues.OPEN
        and not started_issues.waits_for_a_person(answer, skipped)
    }
    blockers = dict.fromkeys(
        str(held["number"])
        for answer in found.values()
        for held in started_issues.open_blockers(answer)
    )
    return Issues(
        {number: answer["body"] for number, answer in found.items()},
        [number for number in blockers if number not in found],
    )


def in_the_tests(root: Path, tips: Iterable[str], names: set[str]) -> set[str]:
    if not names:
        return set()
    asked = ("grep", "-howE", "|".join(sorted(names)), *tips, "--", "test/")
    return set(rules.run_git(root, asked, (0, 1)).stdout.split())


def untested(root: Path, tips: Iterable[str], needed: dict[str, str]) -> list[str]:
    cases = [
        (number, " ".join(case.split()))
        for number, body in needed.items()
        for case in CASE.findall(body)
    ]
    there = in_the_tests(root, tips, {name for _, case in cases for name in TEST.findall(case)})
    return [
        f"#{number} {case[:CASE_LENGTH]}"
        for number, case in cases
        if there.isdisjoint(TEST.findall(case))
    ]


def lacking(
    root: Path, tips: list[str], changes: dict[str, str], issues: Issues
) -> list[str]:
    needed = issues.bodies
    refs = {
        commit: set(started_issues.REFS.findall(message))
        for commit, message in (changes | red_runs.changes_to_deltahdl(root, ["HEAD"])).items()
    }
    named = {number for commit in changes for number in refs[commit]}
    loose = commit_files.status_paths(root, ".")
    found = {
        BLOCKED: [f"#{number}" for number in issues.blockers],
        UNNAMED: [f"#{number}" for number in needed if number not in named],
        UNTESTED: untested(root, tips, needed),
        LOOSE: sorted(path for path in loose if path.startswith(red_runs.HELD)),
        BEHIND: [
            commit
            for commit, numbers in refs.items()
            if commit not in changes and not numbers.isdisjoint(needed)
        ],
        STRAY: [
            commit for commit in changes if refs[commit] and refs[commit].isdisjoint(needed)
        ],
    }
    return [f"  {title} {red_runs.told_short(names)}." for title, names in found.items() if names]


def mends_a_run(root: Path, messages: Iterable[str], skipped: frozenset[str]) -> bool:
    broken = {told["name"] for told in red_runs.without_a_fix(root, skipped)}
    return all(any(red_runs.named(message, name) for name in broken) for message in messages)


def problems(data: rules.Event, root: Path, pushes: Iterable[str]) -> list[str]:
    tips, skipped = red_runs.every_tip(root, pushes), autopilot.skipped_in(data)
    changes = red_runs.changes_to_deltahdl(root, tips)
    if not changes or mends_a_run(root, changes.values(), skipped):
        return []
    tasks = guard_task.open_tasks(data)
    wrong = guard_task.held_back(tasks)
    if wrong is not None:
        return [wrong]
    number = guard_task.first(tasks)
    task = tasks[number]
    left = [
        *lacking(root, tips, changes, issues_of(root, task.text, skipped)),
        *design_tests.missing(root, tips, rules.scratch_dir(data)),
    ]
    return [HALF.format(number=number, subject=task.subject), *left, WHOLE] if left else []


def changed_by_issue(root: Path, tips: Iterable[str], issues: set[str]) -> dict[str, set[str]]:
    found = dict[str, set[str]]()
    for tip in tips:
        for _, message, paths in red_runs.commits(root, f"origin/{red_runs.MAIN}..{tip}"):
            code = set(filter(guard_task.is_code, paths))
            for number in issues.intersection(started_issues.REFS.findall(message)):
                found.setdefault(number, set()).update(code)
    return {number: found[number] for number in sorted(found, key=int) if found[number]}


def groups(changed: dict[str, set[str]]) -> list[list[str]]:
    found: list[tuple[list[str], set[str]]] = []
    for number, paths in changed.items():
        near = [group for group in found if not group[1].isdisjoint(paths)]
        found = [group for group in found if group[1].isdisjoint(paths)]
        numbers = [each for group in near for each in group[0]]
        found.append(([*numbers, number], paths.union(*(group[1] for group in near))))
    return [numbers for numbers, _ in found]


def apart(data: rules.Event, root: Path, pushes: Iterable[str]) -> list[str]:
    tasks = guard_task.open_tasks(data)
    if guard_task.held_back(tasks) is not None:
        return []
    number = guard_task.first(tasks)
    task = tasks[number]
    issues = set(guard_task.ISSUE.findall(task.text))
    found = groups(changed_by_issue(root, red_runs.every_tip(root, pushes), issues))
    if len(found) < 2:
        return []
    shown = "; ".join(map(guard_task.describe, found))
    return [APART.format(number=number, subject=task.subject, groups=shown)]


def main() -> None:
    data = rules.read_input()
    pushes = guard_bash.called(data, "push")
    if rules.from_agent(data) or not pushes:
        return
    root = rules.project_dir(data).resolve()
    try:
        told = problems(data, root, pushes)
    except started_issues.Unanswered as error:
        told = [str(error)]
    except red_runs.Unreadable as error:
        told = red_runs.unread(red_runs.record_path(root), error)
    if told:
        rules.deny(told, [])
        return
    noted = apart(data, root, pushes)
    if noted:
        rules.emit_context("PreToolUse", noted)


if __name__ == "__main__":
    main()
