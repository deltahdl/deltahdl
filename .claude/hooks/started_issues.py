import json
import os
import re
import subprocess
import time
from collections.abc import Iterable
from pathlib import Path
from typing import Any, NamedTuple

import red_runs
import rules

CLOSED = "issues_closed.json"
BEGAN = "bf7434407c89908112372057bb747372f96eec2d"
REFS = re.compile(r"^Refs #(\d+)$", re.MULTILINE)
OPEN = "OPEN"
LABELS = "labels(first: 20) { nodes { name } }"
FIELDS = f"state {LABELS} blockedBy(first: 20) {{ nodes {{ number state {LABELS} }} }}"
ASKING_SECONDS = 6
DELAYS = (1, 2)
Answer = dict[str, Any]


class Started(NamedTuple):
    left: dict[str, str | None]
    names: tuple[str, ...]


class Unanswered(RuntimeError):
    pass


def commits(root: Path, tip: str, form: str) -> str:
    known = rules.git_says(root, "rev-parse", "--quiet", "--verify", f"{BEGAN}^{{commit}}")
    span = f"{BEGAN}..{tip}" if known else tip
    return rules.git(root, "log", "--reverse", f"--format={form}", span)


def last_commits(root: Path) -> dict[str, str]:
    found: dict[str, str] = {}
    for entry in commits(root, "HEAD", "%x1e%H%x1f%B").split("\x1e")[1:]:
        commit, _, message = entry.partition("\x1f")
        for number in REFS.findall(message):
            found.pop(number, None)
            found[number] = commit
    return found


def ask(root: Path, numbers: Iterable[str]) -> dict[str, Answer | None]:
    asked = " ".join(f"i{number}: issue(number: {number}) {{ {FIELDS} }}" for number in numbers)
    query = (
        "query($owner: String!, $name: String!)"
        f" {{ repository(owner: $owner, name: $name) {{ {asked} }} }}"
    )
    done = subprocess.run(
        ["gh", "api", "graphql", "-F", "owner={owner}", "-F", "name={repo}", "-f",
         f"query={query}"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
        timeout=ASKING_SECONDS,
    )
    told = json.loads(done.stdout) if done.stdout.strip() else {}
    found = (told.get("data") or {}).get("repository")
    unknown = all(error.get("type") == "NOT_FOUND" for error in told.get("errors", []))
    if found is None or not unknown:
        raise ValueError(f"gh exited with status {done.returncode}: {done.stderr.strip()[:300]}")
    return {key.removeprefix("i"): answer for key, answer in found.items()}


def answers(root: Path, numbers: Iterable[str]) -> dict[str, Answer | None]:
    asked, delays = list(numbers), iter(DELAYS)
    while True:
        try:
            return ask(root, asked)
        except (OSError, subprocess.TimeoutExpired, ValueError) as error:
            delay = next(delays, None)
            if delay is None:
                raise Unanswered(
                    "GitHub did not say which of the issues that commits name are still open"
                    f" ({len(DELAYS) + 1} tries, the last ending in {type(error).__name__}:"
                    f" {error}), so whether the work already started is finished is unknown. Try"
                    " again once gh answers."
                ) from error
        time.sleep(delay)


def still_open(root: Path, last: dict[str, str]) -> dict[str, Answer]:
    place = red_runs.record_path(root).with_name(CLOSED)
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


def started(root: Path, skipped: frozenset[str]) -> Started:
    last = last_commits(root)
    green = red_runs.green(root)
    judged = set(commits(root, green, "%H").split()) if green else set[str]()
    left, names = dict[str, str | None](), dict[str, None]()
    for number, answer in still_open(root, last).items():
        blockers = [held for held in answer["blockedBy"]["nodes"] if held["state"] == OPEN]
        if any(for_a_person(each, skipped) for each in (answer, *blockers)):
            continue
        first = [str(held["number"]) for held in blockers]
        names |= dict.fromkeys([number, *first])
        if last[number] in judged:
            left |= {
                each: last.get(each)
                for each in first or [number]
                if each not in last or last[each] in judged
            }
    return Started(left, tuple(names))


def main() -> None:
    left = started(Path.cwd(), frozenset()).left
    for number, commit in left.items():
        named = f"last named by {commit[:9]}" if commit else "blocks a started issue"
        print(f"#{number} {named}")
    print(f"{len(left)} to finish before anything new is started")


if __name__ == "__main__":
    main()
