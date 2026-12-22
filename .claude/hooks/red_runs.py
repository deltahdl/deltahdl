import functools
import json
import re
import shlex
from collections import Counter
from collections.abc import Iterable
from pathlib import Path

import rules

RECORD = "judge_run.json"
GAPS = tuple(f"assert-coverage-{tier}-tests: " for tier in ("unit", "integration", "e2e"))
MAIN = "main"
REDIRECTED = re.compile(r"\s\d*[<>].*")
EVERY_BRANCH = {"--all", "--branches", "--mirror"}
VALUED = {"-o", "--push-option", "--receive-pack", "--exec", "--repo"}
HELD = ("src/", "test/src/", "lib/cpp/")
SHOWN_NAMES = 12
NONE: frozenset[str] = frozenset()
Failure = dict[str, str]
Waits = dict[str, frozenset[str]]


class Unreadable(ValueError):
    pass


def record_path(root: Path) -> Path:
    folder = rules.git(root, "rev-parse", "--path-format=absolute", "--git-common-dir")
    return Path(folder.strip()) / RECORD


def entries(path: Path) -> list[tuple[Failure, Waits]]:
    try:
        held = json.loads(path.read_text())
        return [
            (
                {key: " ".join(entry[key].split()) for key in ("name", "said", "charged")},
                {number: frozenset(labels) for number, labels in entry.get("waits", {}).items()},
            )
            for entry in held["stops"]
        ]
    except FileNotFoundError:
        return []
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        raise Unreadable(f"{type(error).__name__}: {error}") from error


def failures(path: Path, skipped: frozenset[str] = NONE) -> list[Failure]:
    return [
        failure
        for failure, waits in entries(path)
        if not any(labels & skipped for labels in waits.values())
    ]


def left_out(path: Path, skipped: frozenset[str]) -> str:
    found: dict[str, set[str]] = {}
    for failure, waits in entries(path):
        for number, labels in waits.items():
            if labels & skipped:
                found.setdefault(failure["name"], set()).add(number)
    if not found:
        return ""
    names = ", ".join(f"{name} ({', '.join(sorted(by))})" for name, by in found.items())
    return (
        " These failures hold no push, since this autopilot run skips a label of the open issue"
        f" each waits on: {names}."
    )


def sole_job(root: Path, skipped: frozenset[str] = NONE) -> str | None:
    path = record_path(root)
    names = list(dict.fromkeys(failure["name"] for failure in failures(path, skipped)))
    if not names:
        return None
    more = len(names) - SHOWN_NAMES
    left = f" and {more} more, every one under stops in {path}" if more > 0 else ""
    return (
        f"{rules.RED_RULES} The failures: {', '.join(names[:SHOWN_NAMES])}{left}."
        f"{left_out(path, skipped)}"
    )


def positional(words: Iterable[str]) -> list[str]:
    found = []
    stream = iter(words)
    for word in stream:
        if word in VALUED:
            next(stream, None)
        elif not word.startswith("-"):
            found.append(word)
    return found


def sent_by_default(root: Path, branch: str) -> bool:
    place = f"refs/heads/{branch}"
    target = rules.git(root, "for-each-ref", "--format=%(push:short)", place).strip()
    return MAIN in (branch, target.partition("/")[2])


def tips(root: Path, arguments: str) -> list[str]:
    try:
        words = shlex.split(REDIRECTED.sub("", arguments))
    except ValueError:
        return ["HEAD"]
    if EVERY_BRANCH & set(words):
        return [MAIN]
    branch = rules.git(root, "branch", "--show-current").strip()
    refspecs = positional(words)[1:]
    if not refspecs:
        return ["HEAD"] if "--tags" not in words and sent_by_default(root, branch) else []
    found = []
    for refspec in refspecs:
        source, colon, target = refspec.removeprefix("+").partition(":")
        target = (target if colon else source).removeprefix("refs/heads/")
        if "$" in refspec or "`" in refspec:
            found.append("HEAD")
        elif "*" in target or not source and not target:
            found.append(MAIN)
        elif target == MAIN or target == "HEAD" and branch == MAIN:
            found.append(source or "HEAD")
    return found


@functools.lru_cache(maxsize=2)
def on_one_line(text: str) -> str:
    return " ".join(text.split())


def named(text: str, name: str) -> bool:
    edges = rf"(?<![\w./~-])(?<!::){re.escape(name)}(?![\w-]|[./]\w|::)"
    line = on_one_line(text)
    return name in line and re.search(edges, line) is not None


def cut(lines: list[str], path: Path) -> list[str]:
    more = len(lines) - SHOWN_NAMES
    left = [f"  and {more} more, every one under stops in {path}"] if more > 0 else []
    return lines[:SHOWN_NAMES] + left


def touches_deltahdl(root: Path, sent: Iterable[str]) -> bool:
    for tip in sent:
        listed = rules.git(
            root, "log", "--format=", "--name-only", "--no-renames", f"origin/{MAIN}..{tip}"
        )
        if any(name.startswith(HELD) for name in listed.splitlines()):
            return True
    return False


def unnamed(root: Path, text: str, sent: str, skipped: frozenset[str] = NONE) -> list[str]:
    path = record_path(root)
    try:
        held = failures(path, skipped)
    except Unreadable as error:
        return [
            f"{path}, where judge_run.py keeps what its last verdict listed, cannot be read"
            f" ({error}), so whether main is red is unknown: mend it by hand, then {sent} again."
        ]
    if not held or any(named(text, name) for name in {failure["name"] for failure in held}):
        return []
    listed = [f"  {told['name']}: {told['said']} (charged to {told['charged']})" for told in held]
    return [
        "\n".join([
            f"The last verdict of judge_run.py lists these failures, and this {sent} names none of"
            " them:",
            *cut(listed, path),
            "Until CI passes the sole job is to fix them. Name each one fixed in the message of the"
            " commit that fixes it, written as it stands here; nothing else a commit says lets the"
            f" {sent} through.{left_out(path, skipped)}",
        ])
    ]


def too_few(root: Path, text: str, skipped: frozenset[str] = NONE) -> list[str]:
    path = record_path(root)
    held = failures(path, skipped)
    gaps = Counter(told["name"] for told in held if told["said"].startswith(GAPS))
    left = {name: count for name, count in gaps.items() if not named(text, name)}
    closed = gaps.total() - sum(left.values())
    least = min(rules.LEAST_GAPS, gaps.total())
    if closed >= least:
        return []
    return [
        "\n".join([
            f"This push names {closed} of the {gaps.total()} coverage gaps the last verdict of"
            f" judge_run.py lists, and it has to close at least {least}. Close {least - closed}"
            " more before it goes out, naming each function in the message of the commit that"
            " closes its gaps. A name counts every gap listed under it, so write one only when none"
            f" of them is left open.{left_out(path, skipped)} The functions not named yet, each"
            " with its number of gaps:",
            *cut([f"  {name}: {count}" for name, count in left.items()], path),
        ])
    ]


def problems(
    root: Path, pushes: Iterable[str], message: str, skipped: frozenset[str] = NONE
) -> list[str]:
    sent = list(dict.fromkeys(tip for arguments in pushes for tip in tips(root, arguments)))
    if not sent or not touches_deltahdl(root, sent):
        return []
    texts = [rules.git(root, "log", "--format=%B", f"origin/{MAIN}..{tip}") for tip in sent]
    text = "\n".join([*texts, message])
    return unnamed(root, text, "push", skipped) or too_few(root, text, skipped)
