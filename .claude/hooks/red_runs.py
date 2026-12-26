import fcntl
import functools
import json
import re
import shlex
from collections import Counter
from collections.abc import Iterable, Iterator
from pathlib import Path

import rules

RECORD = "judge_run.json"
LOCK = "judge_run.lock"
DELTAHDL = "deltahdl.yml"
DELTAHDL_LOCK = "deltahdl_run.lock"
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
PUSH = re.compile(r"[0-9a-f]{40}")
NAMES = ("--name-only", "--no-renames")
NONE: frozenset[str] = frozenset()
Failure = dict[str, str]
Waits = dict[str, frozenset[str]]


class Unreadable(ValueError):
    pass


def record_path(root: Path) -> Path:
    folder = rules.git(root, "rev-parse", "--path-format=absolute", "--git-common-dir")
    return Path(folder.strip()) / RECORD


def held_elsewhere(path: Path) -> bool:
    try:
        held = path.open()
    except FileNotFoundError:
        return False
    with held:
        try:
            fcntl.flock(held, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
    return False


def running(root: Path) -> bool:
    return held_elsewhere(record_path(root).with_name(LOCK))


def deltahdl_runs(root: Path) -> bool:
    return held_elsewhere(record_path(root).with_name(DELTAHDL_LOCK))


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


def noted(path: Path) -> Iterator[tuple[str, str, str]]:
    for note in sorted(path.with_name(WATCHED).glob(f"*{NOTE}")):
        held = json.loads(note.read_text())
        for name in held["names"]:
            yield note.name.partition(".")[0], held["sha"], name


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


def merged_files(root: Path, commit: str, parents: list[str]) -> set[str]:
    bases = parents
    clashing: list[str] = []
    if len(parents) == 2:
        tree, clashing = rules.git_merge(root, *parents)
        bases = [tree]
    found = [rules.git_names(root, "diff", *NAMES, base, commit) for base in bases]
    return {name for names in (*found, clashing) for name in names}


def commits(root: Path, span: str) -> Iterator[tuple[str, str, list[str]]]:
    asked = ("--format=//%h%x00%p%x00%B", "--diff-merges=off", *NAMES, span)
    log = rules.git(root, "log", "-z", *asked).removesuffix("\0")
    for entry in f"\0{log}".split("\0//")[1:]:
        commit, parents, rest = entry.split("\0", 2)
        message, _, names = rest.partition("\0\n")
        if " " in parents:
            yield commit, message, sorted(merged_files(root, commit, parents.split()))
        else:
            yield commit, message, names.split("\0") if names else []


def changes_to_deltahdl(root: Path, sent: Iterable[str]) -> dict[str, str]:
    return {
        commit: message
        for tip in sent
        for commit, message, names in commits(root, f"origin/{MAIN}..{tip}")
        if any(name.startswith(HELD) for name in names)
    }


def unread(path: Path, error: Unreadable) -> list[str]:
    return [
        f"{path}, where judge_run.py keeps what its last verdict listed, cannot be read"
        f" ({error}), so whether main is red is unknown: mend it by hand, then try again."
    ]


def shown_by(told: Failure, judged: str) -> str:
    return told["charged"] if PUSH.fullmatch(told["charged"]) else judged


def without_a_fix(root: Path, skipped: frozenset[str]) -> list[Failure]:
    path = record_path(root)
    first = outside_the_gates(failures(path, skipped))
    judged = json.loads(path.read_text())["sha"] if first else ""
    listed = [(shown_by(told, judged), told) for told in first]
    if running(root):
        listed += [
            (sha, {"name": name, "said": f"it failed in the run of {workflow}", "charged": sha})
            for workflow, sha, name in noted(path)
        ]
    sent = {
        sha: rules.git(root, "log", "--format=%B", f"{sha}..origin/{MAIN}") for sha, _ in listed
    }
    return [told for sha, told in listed if not named(sent[sha], told["name"])]


def unnamed(
    root: Path, text: str, held: list[Failure], skipped: frozenset[str]
) -> list[str]:
    if not held or any(named(text, name) for name in {failure["name"] for failure in held}):
        return []
    path = record_path(root)
    listed = [f"  {told['name']}: {told['said']} (charged to {told['charged']})" for told in held]
    return [
        "\n".join([
            "No fix of these failures is pushed, and this push names none of them:",
            *cut(listed, path),
            "Until the fix of each is pushed, no push that changes deltahdl goes out without the"
            " fix of one. Name each one fixed in the message of the commit that fixes it, written"
            " as it stands here; nothing else a commit says lets the push through."
            f"{left_out(path, skipped)}",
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


def stray_commits(changes: dict[str, str], held: list[Failure]) -> list[str]:
    names = {failure["name"] for failure in held}
    stray = [
        commit
        for commit, message in changes.items()
        if names and not any(named(message, name) for name in names)
    ]
    if not stray:
        return []
    return [
        f"A job other than {' and '.join(EXCEPTED)} fails, and these commits of the push change"
        f" deltahdl without naming a failure of another job: {', '.join(stray)}. The fixes of those"
        " failures go out alone: put their commits first, and push the last of them as"
        f" <commit>:{MAIN}. The rest can go out once those are pushed."
    ]


def fixed_files(root: Path, names: Iterable[str]) -> set[str]:
    listed = list(names)
    return {
        path
        for _, message, paths in commits(root, f"origin/{MAIN}..HEAD")
        if any(path.startswith(HELD) for path in paths)
        and any(named(message, name) for name in listed)
        for path in paths
    }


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
    changes, text = pushed(root, every_tip(root, pushes), message)
    if not changes:
        return []
    try:
        held = without_a_fix(root, skipped)
    except Unreadable as error:
        return unread(record_path(root), error)
    return unnamed(root, text, held, skipped) or stray_commits(changes, held)
