import re
from collections.abc import Iterable
from pathlib import Path
from typing import NamedTuple

import autopilot
import commit_files
import design_tests
import findings
import github
import guard_bash
import guard_task
import red_runs
import rules
import started_issues
import test_readings

CASE = re.compile(r"^ *[-*] \[ \] (.+(?:\n(?! *(?:[-*] |#|$)).+)*)", re.MULTILINE)
TEST = re.compile(r"\b[A-Z]\w*\.(?!DISABLED_)([A-Z]\w*)")
FIELDS = f"body {started_issues.FIELDS}"
CASE_LENGTH = 90
HALF = (
    "One push finishes the whole task in progress, #{number} ({subject}), and this one does not:"
)
ASIDE = {started_issues.HOOKS_LABEL, "memories"}
UNNAMED = (
    "These open issues of the task have no commit: one of this push that changes deltahdl and has"
    " their Refs line, or, for an issue about the hooks or the memories, any that has it:"
)
BLOCKED = (
    "These open issues block the task, and it does not name them. Solve each in this push too,"
    " named in the title of the task, or before it, in a task in front of this one:"
)
UNTESTED = (
    "These cases, still unticked in the bodies of those issues, name no test that is in the pushed"
    " tree under its plain name (write Suite.Name beside each case once its test is committed):"
)
LOOSE = "These changes of deltahdl are not committed:"
BEHIND = "These commits of the task stand after the one it sends:"
STRAY = "These commits name issues, and none that is open in the task:"
FOUND = (
    "  These issues were filed along the way, and no task's title names them: {names}. A problem"
    " found while other work goes on is solved in the push of that work, so name each in the title"
    " of this task and solve it here. One the user asked for gets a task of its own, and one only a"
    f" person can decide gets the label '{rules.DECISION_LABEL}'."
)
MENDS = "This push mends a failing run, and is held to the standard as every other:"
WHOLE = (
    "Finish what is missing, commit it, and push the task once. Its issues are those its subject"
    " and description name; TaskUpdate takes out one that is only mentioned there. The fixes of a"
    " failing run still go out alone."
)


class Issues(NamedTuple):
    bodies: dict[str, str]
    blockers: list[str]
    aside: set[str]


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
        {number for number, answer in found.items() if started_issues.labels(answer) & ASIDE},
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
    told = {number for tip in tips for number in started_issues.committed(root, tip)}
    named |= issues.aside & told
    tested = {number: body for number, body in needed.items() if number not in issues.aside}
    loose = commit_files.status_paths(root, ".")
    found = {
        BLOCKED: [f"#{number}" for number in issues.blockers],
        UNNAMED: [f"#{number}" for number in needed if number not in named],
        UNTESTED: untested(root, tips, tested),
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


def mends_a_run(root: Path, messages: Iterable[str]) -> bool:
    broken = {told.name for told in red_runs.without_a_fix(root)}
    return all(any(red_runs.named(message, name) for name in broken) for message in messages)


def problems(data: rules.Event, root: Path, pushes: Iterable[str]) -> list[str]:
    tips, skipped = red_runs.every_tip(root, pushes), autopilot.skipped_in(data)
    changes = red_runs.changes_to_deltahdl(root, tips)
    if not changes:
        return []
    scratch = rules.scratch_dir(data)
    unread = test_readings.missing(root, tips, scratch)
    if mends_a_run(root, changes.values()):
        return [MENDS, *unread] if unread else []
    tasks = guard_task.open_tasks(data)
    wrong = guard_task.held_back(tasks)
    if wrong is not None:
        return [wrong]
    number = guard_task.first(tasks)
    task = tasks[number]
    found = findings.unsolved(root, scratch, tasks.values(), skipped)
    left = dict.fromkeys([
        *lacking(root, tips, changes, issues_of(root, task.text, skipped)),
        *([FOUND.format(names=guard_task.describe(found))] if found else []),
        *design_tests.missing(root, tips, scratch),
        *unread,
    ])
    return [HALF.format(number=number, subject=task.subject), *left, WHOLE] if left else []


def main() -> None:
    data = rules.read_input()
    pushes = guard_bash.called(data, "push")
    if rules.from_agent(data) or not pushes:
        return
    root = rules.project_dir(data).resolve()
    try:
        told = problems(data, root, pushes)
    except github.Unanswered as error:
        told = [str(error)]
    if told:
        rules.deny(told, [])


if __name__ == "__main__":
    main()
