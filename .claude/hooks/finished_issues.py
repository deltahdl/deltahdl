import json
import re
import subprocess
import time
from collections.abc import Iterable
from pathlib import Path
from typing import Any, NamedTuple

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
TEST_LINE = r"^(TEST(_F|_P)?|INSTANTIATE_TEST_SUITE_P)\("
DECLARED = re.compile(
    r"^(?:(TEST(?:_F|_P)?)|INSTANTIATE_TEST_SUITE_P)\(\s*(\w+),\s*(\w+)", re.MULTILINE
)
TEST = re.compile(r"\b(?=(\w+[./]\w+))")
FUNCTION = re.compile(r"`(?:delta::)?([\w:~]+)")
OFF = "DISABLED_"
UNNAMED = "(anonymous namespace)::"
GATE = "assert-coverage-"
FIRST = (
    "No test these name is still disabled and no function they name has a gap listed, so take them"
    " first, opening each test before the issue is closed"
)
Answer = dict[str, Any]


class Run(NamedTuple):
    enabled: frozenset[str]
    disabled: frozenset[str]
    gaps: frozenset[str]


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


def functions_in(text: str) -> frozenset[str]:
    return frozenset(FUNCTION.findall(text.replace(UNNAMED, "")))


def run_at(root: Path, sha: str, gaps: Iterable[str]) -> Run:
    asked = ("grep", "-hE", "-A1", TEST_LINE, sha, "--", "test/src")
    cases, disabled, partly = set[str](), set[str](), set[str]()
    for case, first, second in DECLARED.findall(rules.run_git(root, asked, (0, 1)).stdout):
        written = f"{first}{'.' if case else '/'}{second}"
        name = written.replace(OFF, "")
        if name != written:
            disabled.add(name)
            partly.update([] if case else [second])
        elif case:
            cases.add(name)
    return Run(
        frozenset(name for name in cases if name.partition(".")[0] not in partly),
        frozenset(disabled),
        functions_in(" ".join(f"`{name}" for name in gaps)),
    )


def names_in(answer: Answer) -> tuple[frozenset[str], frozenset[str]]:
    body = answer["body"] or ""
    gated = any(label["name"].startswith(GATE) for label in answer["labels"]["nodes"])
    tests = frozenset(TEST.findall(body.replace(OFF, "")))
    return tests, functions_in(body) if gated else frozenset()


def still_open(answer: Answer, run: Run) -> bool:
    tests, functions = names_in(answer)
    return bool(tests & run.disabled or functions & run.gaps)


def looks_solved(answer: Answer, run: Run) -> bool:
    tests, functions = names_in(answer)
    return bool(tests & run.enabled or functions)


def unsettled(answer: Answer, commit: str, skipped: frozenset[str]) -> bool:
    if answer["state"] != "OPEN":
        return False
    labels = {label["name"] for label in answer["labels"]["nodes"]}
    if labels & (skipped | {rules.DECISION_LABEL}):
        return False
    return not says_what_is_left(answer["body"] or "", commit)


def problems(
    root: Path, mark: Path, sha: str, skipped: frozenset[str], gaps: Iterable[str]
) -> list[str]:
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
    held = {
        number: answer
        for number, commit in named.items()
        if (answer := told[number]) and unsettled(answer, commit, skipped)
    }
    run = run_at(root, sha, gaps)
    left = {number: answer for number, answer in held.items() if not still_open(answer, run)}
    if not left:
        mark.write_text(f"{sha}\n")
        return []
    listed = ", ".join(f"#{number} ({named[number][:9]})" for number in left)
    first = ", ".join(f"#{number}" for number, answer in left.items() if looks_solved(answer, run))
    return [
        f"{rules.SETTLE_RULES} The {len(left)} left: {listed}."
        + (f" {FIRST}: {first}." if first else "")
    ]
