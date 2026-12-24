import fcntl
import functools
import json
import re
import shlex
from collections import Counter
from collections.abc import Iterable
from pathlib import Path

import push_runs
import rules

RECORD = "judge_run.json"
LOCK = "judge_run.lock"
WATCHED = "watched"
NOTE = ".red"
EXCEPTED = ("assert-coverage-unit-tests", "assert-coverage-integration-tests")
GAPS = tuple(f"{gate}: " for gate in EXCEPTED)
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


def running(root: Path) -> bool:
    try:
        held = record_path(root).with_name(LOCK).open()
    except FileNotFoundError:
        return False
    with held:
        try:
            fcntl.flock(held, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
    return False


def green(root: Path) -> str | None:
    try:
        held = json.loads(record_path(root).read_text())
    except FileNotFoundError:
        return None
    sha: str | None = held.get("green")
    return sha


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


def outside_the_gates(held: Iterable[Failure]) -> list[Failure]:
    return [
        told
        for told in held
        if told["name"] not in EXCEPTED and not told["said"].startswith(GAPS)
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
    held = failures(path, skipped)
    if not held:
        return None
    first = outside_the_gates(held)
    names = list(dict.fromkeys(failure["name"] for failure in first or held))
    more = len(names) - SHOWN_NAMES
    left = f" and {more} more, every one under stops in {path}" if more > 0 else ""
    opening = (
        [f"{rules.RED_RULES} The failures"]
        if first
        else [*batch_problems(root, skipped), f"{rules.GAP_RULES} The functions with gaps"]
    )
    return (
        f"{' '.join(opening)}: {', '.join(names[:SHOWN_NAMES])}{left}.{left_out(path, skipped)}"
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


def changes_to_deltahdl(root: Path, sent: Iterable[str]) -> dict[str, str]:
    found = {}
    for tip in sent:
        shown = "--format=%x1e%h%x1f%B%x1f"
        log = rules.git(
            root, "log", shown, "--name-only", "--no-renames", f"origin/{MAIN}..{tip}"
        )
        for entry in log.split("\x1e")[1:]:
            commit, message, names = entry.split("\x1f")
            if any(name.startswith(HELD) for name in names.splitlines()):
                found[commit] = message
    return found


def unread(path: Path, error: Unreadable) -> list[str]:
    return [
        f"{path}, where judge_run.py keeps what its last verdict listed, cannot be read"
        f" ({error}), so whether main is red is unknown: mend it by hand, then try again."
    ]


def unnamed(root: Path, text: str, skipped: frozenset[str] = NONE) -> list[str]:
    path = record_path(root)
    try:
        held = failures(path, skipped)
    except Unreadable as error:
        return unread(path, error)
    asked = outside_the_gates(held)
    if not asked or any(named(text, name) for name in {failure["name"] for failure in asked}):
        return []
    listed = [f"  {told['name']}: {told['said']} (charged to {told['charged']})" for told in asked]
    return [
        "\n".join([
            "The last verdict of judge_run.py lists these failures, and this push names none of"
            " them:",
            *cut(listed, path),
            f"Until a run passes every job but {' and '.join(EXCEPTED)}, whose gaps wait until"
            " then, no push goes out without the fix of one. Name each one fixed in the message of"
            " the commit that fixes it, written as it stands here; nothing else a commit says lets"
            f" the push through.{left_out(path, skipped)}",
        ])
    ]


def batch_problems(root: Path, skipped: frozenset[str] = NONE) -> list[str]:
    if running(root):
        return []
    path = record_path(root)
    try:
        held = failures(path, skipped)
    except Unreadable as error:
        return unread(path, error)
    if not held or outside_the_gates(held):
        return []
    judged = json.loads(path.read_text()).get("sha")
    latest = rules.git(root, "rev-parse", f"origin/{MAIN}").strip()
    if judged == latest:
        return []
    return [
        f"The last verdict of judge_run.py is of {judged}, and origin/{MAIN} is at {latest}, so"
        " whether its run is green is unknown, and the next batch of coverage gaps waits for"
        f" it: judge it with python3 .claude/scripts/judge_run.py {latest} first."
    ]


def stray_commits(
    root: Path, changes: dict[str, str], skipped: frozenset[str] = NONE
) -> list[str]:
    first = outside_the_gates(failures(record_path(root), skipped))
    names = {failure["name"] for failure in first}
    stray = [
        commit
        for commit, message in changes.items()
        if names and not any(named(message, name) for name in names)
    ]
    if not stray:
        return []
    return [
        f"The last run is not green in every job but {' and '.join(EXCEPTED)}, and these commits of"
        f" the push change deltahdl without naming a failure of another job: {', '.join(stray)}."
        " The fixes of those failures go out alone: put their commits first, and push the last of"
        f" them as <commit>:{MAIN}. The rest wait for a green run."
    ]


def fixed_files(root: Path, names: Iterable[str]) -> set[str]:
    listed = list(names)
    fixes = [
        commit
        for commit, message in changes_to_deltahdl(root, ["HEAD"]).items()
        if any(named(message, name) for name in listed)
    ]
    shown = ("show", "--name-only", "--no-renames", "--format=")
    return {name for commit in fixes for name in rules.git(root, *shown, commit).splitlines()}


def told_short(names: list[str]) -> str:
    more = len(names) - SHOWN_NAMES
    return ", ".join(names[:SHOWN_NAMES]) + (f" and {more} more" if more > 0 else "")


def every_tip(root: Path, pushes: Iterable[str]) -> list[str]:
    return list(dict.fromkeys(tip for arguments in pushes for tip in tips(root, arguments)))


def pushed(root: Path, sent: list[str], message: str) -> tuple[dict[str, str], str]:
    texts = [rules.git(root, "log", "--format=%B", f"origin/{MAIN}..{tip}") for tip in sent]
    return changes_to_deltahdl(root, sent), "\n".join([*texts, message])


def short_of_the_aim(
    root: Path, pushes: Iterable[str], message: str, skipped: frozenset[str] = NONE
) -> list[str]:
    changes, text = pushed(root, every_tip(root, pushes), message)
    held = failures(record_path(root), skipped) if changes else []
    if outside_the_gates(held):
        return []
    gaps = Counter(told["name"] for told in held if told["said"].startswith(GAPS))
    closed = sum(count for name, count in gaps.items() if named(text, name))
    aim = min(rules.GAP_AIM, gaps.total())
    if closed >= aim:
        return []
    return [
        f"This push names {closed} of the {gaps.total()} coverage gaps the last verdict of"
        f" judge_run.py lists, short of the {aim} a batch works towards. It is not refused: tell"
        " the user why it goes out with fewer."
    ]


def problems(
    root: Path, pushes: Iterable[str], message: str, skipped: frozenset[str] = NONE
) -> list[str]:
    sent = every_tip(root, pushes)
    waits = push_runs.problems(root, sent)
    changes, text = pushed(root, sent, message)
    if waits or not changes:
        return waits
    if running(root):
        return [f"This push waits. {rules.CI_RULES}"]
    return (
        unnamed(root, text, skipped)
        or stray_commits(root, changes, skipped)
        or batch_problems(root, skipped)
    )
