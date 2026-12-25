import re
from collections.abc import Iterable
from pathlib import Path

import autopilot
import guard_bash
import guard_task
import red_runs
import rules
import started_issues

ISSUE = re.compile(r"(?<!task )(?<![\w/])#(\d+)\b")
CASE = re.compile(r"^ *[-*] \[ \] (.+(?:\n(?! *(?:[-*] |#|$)).+)*)", re.MULTILINE)
TEST = re.compile(r"\b[A-Z]\w*\.(?!DISABLED_)([A-Z]\w*)")
HELD = f"state body {started_issues.LABELS}"
FIELDS = f"{HELD} blockedBy(first: 20) {{ nodes {{ number {HELD} }} }}"
CASE_LENGTH = 90
HALF = (
    "One push finishes the whole task in progress, #{number} ({subject}), and this one does not:"
)
UNNAMED = "No commit of it that changes deltahdl has a Refs line for these open issues of the task:"
UNTESTED = (
    "These cases, still unticked in the bodies of those issues, name no test that is in the pushed"
    " tree under its plain name (write Suite.Name beside each case once its test is committed):"
)
LOOSE = "These changes of deltahdl are not committed:"
BEHIND = "These commits of the task stand after the one it sends:"
STRAY = "These commits name issues, and none that is open in the task:"
WHOLE = (
    "Finish what is missing, commit it, and push the task once. Its issues are those its subject"
    " and description name and those linked on GitHub as blocking them; TaskUpdate takes out one"
    " that is only mentioned there. The fixes of a failing run still go out alone."
)


def issues_of(root: Path, text: str, skipped: frozenset[str]) -> dict[str, str]:
    asked, found = dict.fromkeys(ISSUE.findall(text)), dict[str, str]()
    for number, answer in (started_issues.answers(root, asked, FIELDS) if asked else {}).items():
        if answer is None or answer["state"] != started_issues.OPEN:
            continue
        blockers = [
            held for held in answer["blockedBy"]["nodes"] if held["state"] == started_issues.OPEN
        ]
        if not any(started_issues.for_a_person(each, skipped) for each in (answer, *blockers)):
            found[number] = answer["body"]
            found |= {str(held["number"]): held["body"] for held in blockers}
    return found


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
    root: Path, tips: list[str], changes: dict[str, str], needed: dict[str, str]
) -> list[str]:
    refs = {
        commit: set(started_issues.REFS.findall(message))
        for commit, message in (changes | red_runs.changes_to_deltahdl(root, ["HEAD"])).items()
    }
    named = {number for commit in changes for number in refs[commit]}
    status = ("status", "--porcelain", "--untracked-files=all", "--", *red_runs.HELD)
    found = {
        UNNAMED: [f"#{number}" for number in needed if number not in named],
        UNTESTED: untested(root, tips, needed),
        LOOSE: [line[3:] for line in rules.git(root, *status).splitlines()],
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
    left = lacking(root, tips, changes, issues_of(root, task.text, skipped))
    return [HALF.format(number=number, subject=task.subject), *left, WHOLE] if left else []


def main() -> None:
    data = rules.read_input()
    pushes = guard_bash.PUSH.findall(guard_bash.outside_heredocs(data["tool_input"]["command"]))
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


if __name__ == "__main__":
    main()
