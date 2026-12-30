import json
import os
import re
from collections.abc import Iterable
from pathlib import Path
from typing import NamedTuple

import github
import red_runs
import rules

CLOSED = "issues_closed.json"
BEGAN = "bf7434407c89908112372057bb747372f96eec2d"
REFS = re.compile(r"^Refs #(\d+)$", re.MULTILINE)
OPEN = "OPEN"
HOOKS_LABEL = "hooks"
LABELS = "labels(first: 20) { nodes { name } }"
FIELDS = f"state {LABELS} blockedBy(first: 20) {{ nodes {{ number state {LABELS} }} }}"
Answer = github.Answer


class Started(NamedTuple):
    left: dict[str, str | None]
    names: tuple[str, ...]


def commits(root: Path, tip: str) -> str:
    known = rules.git_says(root, "rev-parse", "--quiet", "--verify", f"{BEGAN}^{{commit}}")
    span = f"{BEGAN}..{tip}" if known else tip
    return rules.git(root, "log", "--reverse", "--format=%x1e%H%x1f%B", span)


def last_commits(root: Path, tip: str) -> dict[str, str]:
    found: dict[str, str] = {}
    for entry in commits(root, tip).split("\x1e")[1:]:
        commit, _, message = entry.partition("\x1f")
        for number in REFS.findall(message):
            found.pop(number, None)
            found[number] = commit
    return found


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


def still_open(root: Path, last: dict[str, str]) -> dict[str, Answer]:
    place = red_runs.git_folder(root) / CLOSED
    closed = json.loads(place.read_text()) if place.is_file() else {}
    asked = [number for number, commit in last.items() if closed.get(number) != commit]
    found, ended = dict[str, Answer](), dict[str, str]()
    for number, answer in (answers(root, asked) if asked else {}).items():
        if answer is None or answer["state"] != OPEN:
            ended[number] = last[number]
        else:
            found[number] = answer
    if ended:
        partial = place.with_name(f"{place.name}.{os.getpid()}")
        partial.write_text(json.dumps(closed | ended))
        partial.replace(place)
    return found


def for_a_person(answer: Answer, skipped: frozenset[str]) -> bool:
    labels = {label["name"] for label in answer["labels"]["nodes"]}
    return bool(labels & (skipped | {rules.DECISION_LABEL}))


def open_blockers(answer: Answer) -> list[Answer]:
    return [held for held in answer["blockedBy"]["nodes"] if held["state"] == OPEN]


def waits_for_a_person(answer: Answer, skipped: frozenset[str]) -> bool:
    return any(for_a_person(each, skipped) for each in (answer, *open_blockers(answer)))


def to_work(number: str, answer: Answer, skipped: frozenset[str]) -> list[str]:
    if waits_for_a_person(answer, skipped):
        return []
    return [str(held["number"]) for held in open_blockers(answer)] or [number]


def with_label(root: Path, label: str) -> list[Answer]:
    found, after = list[Answer](), ""
    while True:
        listed = f'issues(labels: ["{label}"], states: {OPEN}, first: 100{after})'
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


def labelled(root: Path, label: str, skipped: frozenset[str]) -> list[str]:
    found = [to_work(str(issue["number"]), issue, skipped) for issue in with_label(root, label)]
    return list(dict.fromkeys(number for numbers in found for number in numbers))


def unlabelled(root: Path, skipped: frozenset[str]) -> list[str]:
    asked = github.until_told(lambda: without_label(root))
    found = [
        to_work(number, answer, skipped)
        for number, answer in (answers(root, asked) if asked else {}).items()
        if answer is not None and answer["state"] == OPEN and not answer["labels"]["nodes"]
    ]
    return list(dict.fromkeys(number for numbers in found for number in numbers))


def started(root: Path, skipped: frozenset[str]) -> Started:
    last, pushed = last_commits(root, "HEAD"), last_commits(root, f"origin/{red_runs.MAIN}")
    left, names = dict[str, str | None](), dict[str, None]()
    for number, answer in still_open(root, last).items():
        first = to_work(number, answer, skipped)
        names |= dict.fromkeys([number, *first] if first else [])
        if number in pushed:
            left |= {each: last.get(each) for each in first}
    return Started(left, tuple(names))


def main() -> None:
    left = started(Path.cwd(), frozenset()).left
    for number, commit in left.items():
        named = f"last named by {commit[:9]}" if commit else "blocks a started issue"
        print(f"#{number} {named}")
    print(f"{len(left)} to finish before anything new is started")


if __name__ == "__main__":
    main()
