import json
import re
import subprocess
import time
from collections.abc import Iterable
from pathlib import Path
from typing import Any

import rules

MARK = "issues_settled"
BEGAN = "bf7434407c89908112372057bb747372f96eec2d"
REFS = re.compile(r"^Refs #(\d+)$", re.MULTILINE)
COMMIT = re.compile(r"\b[0-9a-f]{7,40}\b")
QUERY = (
    "query($owner: String!, $name: String!) {{ repository(owner: $owner, name: $name) {{ {} }} }}"
)
FIELDS = "i{0}: issue(number: {0}) {{ state body labels(first: 100) {{ nodes {{ name }} }} }}"
ASKING_SECONDS = 6
DELAYS = (1, 2)
Answer = dict[str, Any]


class Unanswered(RuntimeError):
    pass


def settled_commit(root: Path, mark: Path) -> str | None:
    if mark.exists():
        return mark.read_text().strip()
    known = rules.git_says(root, "rev-parse", "--quiet", "--verify", f"{BEGAN}^{{commit}}")
    return BEGAN if known else None


def named_since(root: Path, settled: str | None, sha: str) -> dict[str, str]:
    span = f"{settled}..{sha}" if settled else sha
    found: dict[str, str] = {}
    for entry in rules.git(root, "log", "--format=%x1e%H%x1f%B", span).split("\x1e")[1:]:
        commit, _, message = entry.partition("\x1f")
        for number in REFS.findall(message):
            found.setdefault(number, commit)
    return found


def ask(numbers: Iterable[str]) -> dict[str, Answer | None]:
    query = QUERY.format(" ".join(FIELDS.format(number) for number in numbers))
    done = subprocess.run(
        ["gh", "api", "graphql", "-F", "owner={owner}", "-F", "name={repo}", "-f",
         f"query={query}"],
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


def answers(numbers: Iterable[str]) -> dict[str, Answer | None]:
    asked, delays = list(numbers), iter(DELAYS)
    while True:
        try:
            return ask(asked)
        except (OSError, subprocess.TimeoutExpired, ValueError) as error:
            delay = next(delays, None)
            if delay is None:
                raise Unanswered(
                    f"{len(DELAYS) + 1} tries, the last ending in {type(error).__name__}: {error}"
                ) from error
        time.sleep(delay)


def says_what_is_left(body: str, commit: str) -> bool:
    text = "\n" + body.replace("\r\n", "\n")
    section = text.partition(f"\n{rules.OPEN_HEADING}\n")[2].partition("\n## ")[0]
    return any(commit.startswith(cited) for cited in COMMIT.findall(section))


def unsettled(answer: Answer | None, commit: str, skipped: frozenset[str]) -> bool:
    if answer is None or answer["state"] != "OPEN":
        return False
    labels = {label["name"] for label in answer["labels"]["nodes"]}
    if labels & (skipped | {rules.DECISION_LABEL}):
        return False
    return not says_what_is_left(answer["body"] or "", commit)


def problems(root: Path, mark: Path, sha: str, skipped: frozenset[str]) -> list[str]:
    settled = settled_commit(root, mark)
    if settled == sha:
        return []
    named = named_since(root, settled, sha)
    try:
        told = answers(named) if named else {}
    except Unanswered as error:
        return [
            "GitHub did not say which of the issues the last pushes name are still open"
            f" ({error}), so whether each one CI has shown solved is closed is unknown, and the"
            " next batch of coverage gaps waits. Try again once gh answers."
        ]
    left = [
        f"#{number} ({commit[:9]})"
        for number, commit in named.items()
        if unsettled(told[number], commit, skipped)
    ]
    if not left:
        mark.write_text(f"{sha}\n")
        return []
    return [f"{rules.SETTLE_RULES} The {len(left)} left: {', '.join(left)}."]
