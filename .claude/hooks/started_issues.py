import json
import re
from collections.abc import Iterable
from pathlib import Path
from typing import NamedTuple

import github
import rules

BEGAN = "bf7434407c89908112372057bb747372f96eec2d"
REFS = re.compile(r"^Refs #(\d+)$", re.MULTILINE)
OPEN, CLOSED = "OPEN", "CLOSED"
HOOKS_LABEL = "hooks"
STARTED_LABEL = "already started"
LABELS = "labels(first: 20) { nodes { name } }"
BLOCKERS = 50
HELD = f"pageInfo {{ hasNextPage }} nodes {{ number state {LABELS} }}"
FIELDS = f"state {LABELS} blockedBy(first: {BLOCKERS}) {{ {HELD} }}"
CUT = (
    f"GitHub holds more than {BLOCKERS} blockers of an issue, and .claude/hooks/started_issues.py"
    " reads no more of them, so which issue comes first is not known. Have it read the rest."
)
Answer = github.Answer


class Started(NamedTuple):
    left: dict[str, str | None]
    names: tuple[str, ...]


def committed(root: Path, tip: str = "HEAD") -> set[str]:
    known = rules.git_says(root, "rev-parse", "--quiet", "--verify", f"{BEGAN}^{{commit}}")
    span = f"{BEGAN}..{tip}" if known else tip
    return set(REFS.findall(rules.git(root, "log", "--format=%B", span)))


def without_label(root: Path) -> list[str]:
    done = github.gh(
        root, "issue", "list", "--state", "open", "--search", "no:label", "--limit", "1000",
        "--json", "number",
    )
    if done.returncode:
        raise github.failed(done)
    return [str(issue["number"]) for issue in json.loads(done.stdout)]


def answers(
    root: Path, numbers: Iterable[str], fields: str = FIELDS
) -> dict[str, Answer | None]:
    keys = {number: f"i{number}" for number in numbers}
    found = github.told_of(root, " ".join(
        f"{key}: issue(number: {number}) {{ {fields} }}" for number, key in keys.items()
    ))
    return {number: found[key] for number, key in keys.items()}


def labels(answer: Answer) -> set[str]:
    return {label["name"] for label in answer["labels"]["nodes"]}


def for_a_person(answer: Answer, skipped: frozenset[str]) -> bool:
    return bool(labels(answer) & (skipped | {rules.DECISION_LABEL}))


def open_blockers(answer: Answer) -> list[Answer]:
    blockers = answer["blockedBy"]
    if blockers["pageInfo"]["hasNextPage"]:
        raise github.Unanswered(CUT)
    return [held for held in blockers["nodes"] if held["state"] == OPEN]


def waits_for_a_person(answer: Answer, skipped: frozenset[str]) -> bool:
    return any(for_a_person(each, skipped) for each in (answer, *open_blockers(answer)))


def to_work(number: str, answer: Answer, skipped: frozenset[str]) -> list[str]:
    if waits_for_a_person(answer, skipped):
        return []
    return [str(held["number"]) for held in open_blockers(answer)] or [number]


def with_label(root: Path, label: str, state: str = OPEN) -> list[Answer]:
    found, after = list[Answer](), ""
    while True:
        listed = f'issues(labels: ["{label}"], states: {state}, first: 100{after})'
        wanted = f"pageInfo {{ hasNextPage endCursor }} nodes {{ number {FIELDS} }}"
        told = github.told_of(root, f"{listed} {{ {wanted} }}")["issues"]
        found += told["nodes"]
        if not told["pageInfo"]["hasNextPage"]:
            return found
        after = f', after: "{told["pageInfo"]["endCursor"]}"'


def about_hooks(root: Path, skipped: frozenset[str]) -> list[str]:
    return [
        str(issue["number"])
        for issue in with_label(root, HOOKS_LABEL)
        if not for_a_person(issue, skipped) and not open_blockers(issue)
    ]


def unlabelled(root: Path, skipped: frozenset[str]) -> list[str]:
    asked = github.until_told(lambda: without_label(root))
    found = [
        to_work(number, answer, skipped)
        for number, answer in (answers(root, asked) if asked else {}).items()
        if answer is not None and answer["state"] == OPEN and not answer["labels"]["nodes"]
    ]
    return list(dict.fromkeys(number for numbers in found for number in numbers))


def started(root: Path, skipped: frozenset[str]) -> Started:
    left, names = dict[str, str | None](), dict[str, None]()
    for answer in with_label(root, STARTED_LABEL):
        number = str(answer["number"])
        first = to_work(number, answer, skipped)
        left |= {each: None if each == number else number for each in first}
        names |= dict.fromkeys([number, *first] if first else [])
    return Started(left, tuple(names))


def main() -> None:
    left = started(Path.cwd(), frozenset()).left
    for number, held in left.items():
        print(f"#{number} " + (f"blocks #{held}" if held else f"is labelled '{STARTED_LABEL}'"))
    print(f"{len(left)} to finish before anything new is started")


if __name__ == "__main__":
    main()
