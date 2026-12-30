import functools
import json
import os
import re
import shlex
import time
from collections.abc import Iterable, Iterator
from pathlib import Path
from typing import NamedTuple

import github
import rules

KEPT = "last_runs.json"
WORKFLOWS = ".github/workflows/"
DELTAHDL = "deltahdl.yml"
EXCEPTED = ("assert-coverage-unit-tests", "assert-coverage-integration-tests")
MAIN = "main"
TRACKING = f"refs/remotes/origin/{MAIN}"
PUSHED = "update by push"
STARTING_SECONDS = 120
ENDED = "COMPLETED"
FAILED = ("FAILURE", "TIMED_OUT", "STARTUP_FAILURE", "ACTION_REQUIRED")
PASSED = "SUCCESS"
LISTED = (
    f'ref(qualifiedName: "refs/heads/{MAIN}") {{ target {{ ... on Commit {{ history(first: 30)'
    " { nodes { oid checkSuites(first: 20) { nodes { status conclusion"
    " workflowRun { databaseId file { path } }"
    f" checkRuns(first: 100, filterBy: {{checkType: LATEST, conclusions: [{', '.join(FAILED)}]}})"
    " { nodes { name } } } } } } } } }"
)
REDIRECTED = re.compile(r"\s\d*[<>].*")
EVERY_BRANCH = {"--all", "--branches", "--mirror"}
VALUED = {"-o", "--push-option", "--receive-pack", "--exec", "--repo"}
HELD = ("src/", "test/src/", "lib/cpp/")
SHOWN_NAMES = 12
NAMES = ("--name-only", "--no-renames")


class Run(NamedTuple):
    number: int
    workflow: str
    sha: str
    ended: bool
    conclusion: str | None
    failed: tuple[str, ...]


class Failure(NamedTuple):
    workflow: str
    sha: str
    name: str

    def ours(self) -> bool:
        return self.workflow == DELTAHDL


class Seen(NamedTuple):
    going: tuple[Run, ...]
    failures: tuple[Failure, ...]


def git_folder(root: Path) -> Path:
    folder = rules.git(root, "rev-parse", "--path-format=absolute", "--git-common-dir")
    return Path(folder.strip())


def pushes(root: Path) -> list[str]:
    entries = rules.git(root, "reflog", "show", "--format=%H %gs", TRACKING).splitlines()
    return [
        sha
        for sha, _, action in (entry.partition(" ") for entry in entries)
        if action == PUSHED
    ]


def listed(root: Path) -> list[Run]:
    history = github.told_of(root, LISTED)["ref"]["target"]["history"]["nodes"]
    found = [
        Run(
            suite["workflowRun"]["databaseId"],
            suite["workflowRun"]["file"]["path"].removeprefix(WORKFLOWS),
            commit["oid"],
            suite["status"] == ENDED,
            suite["conclusion"],
            tuple(job["name"] for job in suite["checkRuns"]["nodes"]),
        )
        for commit in history
        for suite in commit["checkSuites"]["nodes"]
        if suite["workflowRun"] and suite["workflowRun"]["file"]
    ]
    return sorted(found, reverse=True)


def going(runs: Iterable[Run]) -> tuple[Run, ...]:
    return tuple(run for run in runs if run.workflow == DELTAHDL and not run.ended)


def failing(root: Path, runs: Iterable[Run]) -> Iterator[Failure]:
    settled: set[str] = set()
    for run in runs:
        counts = not run.ended or run.conclusion in (*FAILED, PASSED)
        if run.workflow in settled or not counts or not (root / WORKFLOWS / run.workflow).is_file():
            continue
        whole = (run.workflow,) if run.conclusion in FAILED else ()
        for name in run.failed or whole:
            yield Failure(run.workflow, run.sha, name)
        if run.ended:
            settled.add(run.workflow)


def pushed_long_ago(root: Path) -> bool:
    asked = ("reflog", "show", "-1", "--date=unix", "--format=%gd", TRACKING)
    made = rules.git(root, *asked).strip().rpartition("@{")[2].removesuffix("}")
    return not made or time.time() - int(made) >= STARTING_SECONDS


def begun(root: Path, runs: Iterable[Run]) -> bool:
    head = rules.git(root, "rev-parse", TRACKING).strip()
    return any(run.sha == head for run in runs) or pushed_long_ago(root)


def seen(root: Path) -> Seen:
    place, head = git_folder(root) / KEPT, rules.git(root, "rev-parse", TRACKING).strip()
    held = json.loads(place.read_text()) if place.is_file() else {}
    if held.get("sha") == head:
        return Seen((), tuple(Failure(*told) for told in held["failures"]))
    runs = listed(root)
    found = Seen(going(runs), tuple(failing(root, runs)))
    if begun(root, runs) and all(run.ended for run in runs):
        partial = place.with_name(f"{KEPT}.{os.getpid()}")
        partial.write_text(json.dumps({"sha": head, "failures": found.failures}))
        partial.replace(place)
    return found


def forget(root: Path) -> None:
    (git_folder(root) / KEPT).unlink(missing_ok=True)


def deltahdl_runs(root: Path) -> bool:
    return bool(seen(root).going)


def without_a_fix(root: Path, excused: Iterable[str] = EXCEPTED) -> list[Failure]:
    left = [told for told in seen(root).failures if told.name not in excused]
    sent = {
        sha: rules.git(root, "log", "--format=%B", f"{sha}..origin/{MAIN}")
        for sha in {told.sha for told in left}
    }
    return [told for told in left if not named(sent[told.sha], told.name)]


def sole_job(root: Path) -> str | None:
    held = list(dict.fromkeys(told.name for told in without_a_fix(root, ())))
    first = [name for name in held if name not in EXCEPTED]
    if first:
        return f"{rules.RED_RULES} The failures: {told_short(first)}."
    return f"{rules.GAP_RULES} The jobs: {told_short(held)}." if held else None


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


def unnamed(text: str, held: list[Failure]) -> list[str]:
    if not held or any(named(text, told.name) for told in held):
        return []
    lines = [f"  {told.name}: it failed in {told.workflow} at {told.sha}" for told in held]
    more = len(lines) - SHOWN_NAMES
    return [
        "\n".join([
            "No fix of these failures is pushed, and this push names none of them:",
            *lines[:SHOWN_NAMES],
            *([f"  and {more} more, which gh run view shows"] if more > 0 else []),
            "Until the fix of each is pushed, no push that changes deltahdl goes out without the"
            " fix of one. Name each job fixed in the message of the commit that fixes it, written"
            " as it stands here; nothing else a commit says lets the push through. When a job"
            " was run again on GitHub and passes now, gh run list makes the hooks ask anew.",
        ])
    ]


def stray_commits(changes: dict[str, str], held: list[Failure]) -> list[str]:
    names = {told.name for told in held}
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
    wanted = list(names)
    return {
        path
        for _, message, paths in commits(root, f"origin/{MAIN}..HEAD")
        if any(path.startswith(HELD) for path in paths)
        and any(named(message, name) for name in wanted)
        for path in paths
    }


def told_short(names: list[str]) -> str:
    more = len(names) - SHOWN_NAMES
    return ", ".join(names[:SHOWN_NAMES]) + (f" and {more} more" if more > 0 else "")


def every_tip(root: Path, commands: Iterable[str]) -> list[str]:
    return list(dict.fromkeys(tip for arguments in commands for tip in tips(root, arguments)))


def pushed(root: Path, sent: list[str], message: str) -> tuple[dict[str, str], str]:
    texts = [rules.git(root, "log", "--format=%B", f"origin/{MAIN}..{tip}") for tip in sent]
    return changes_to_deltahdl(root, sent), "\n".join([*texts, message])


def problems(root: Path, sent: Iterable[str], message: str) -> list[str]:
    changes, text = pushed(root, every_tip(root, sent), message)
    if not changes:
        return []
    try:
        held = without_a_fix(root)
    except github.Unanswered as error:
        return [str(error)]
    return unnamed(text, held) or stray_commits(changes, held)
