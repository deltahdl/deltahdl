import importlib
import json
import subprocess
import sys
import time
from collections.abc import Container, Iterable
from pathlib import Path
from typing import Any

import rules

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))
TRIGGERS = importlib.import_module("workflow_triggers")
FOLDER = ".github/workflows/"
SUFFIXES = (".yml", ".yaml")
MAIN = "main"
ENDED = "completed"
LISTED = "100"
ASKING_SECONDS = 10
DELAYS = (1, 2)
Run = dict[str, Any]


class Unknown(RuntimeError):
    pass


def started_by(root: Path, tip: str, names: Iterable[str]) -> set[str]:
    changed = list(names)
    found: set[str] = set()
    for path in rules.git(root, "ls-tree", "--name-only", tip, FOLDER).splitlines():
        if not path.endswith(SUFFIXES):
            continue
        text = rules.git(root, "show", f"{tip}:{path}")
        try:
            title, push = TRIGGERS.push_filter(text, path)
        except RuntimeError as error:
            raise Unknown(f"{path} of {tip} cannot be read ({error}); mend it first") from error
        if TRIGGERS.watched(push, MAIN, changed):
            found.add(title)
    return found


def started(root: Path, tip: str) -> set[str]:
    names = rules.git(root, "diff", "--name-only", "--no-renames", f"origin/{MAIN}", tip, "--")
    return started_by(root, tip, names.splitlines())


def ask(root: Path) -> list[Run]:
    done = subprocess.run(
        ["gh", "run", "list", "--branch", MAIN, "--limit", LISTED, "--json",
         "databaseId,workflowName,status"],
        cwd=root, capture_output=True, text=True, check=False, timeout=ASKING_SECONDS,
    )
    if done.returncode != 0:
        raise ValueError(f"exit status {done.returncode}: {done.stderr.strip()[:300]}")
    found: list[Run] = json.loads(done.stdout)
    return found


def latest(root: Path) -> list[Run]:
    said = ""
    for delay in (*DELAYS, None):
        try:
            return ask(root)
        except (OSError, subprocess.TimeoutExpired, ValueError) as error:
            said = f"{type(error).__name__}: {error}"
        if delay is not None:
            time.sleep(delay)
    raise Unknown(
        f"gh run list failed {len(DELAYS) + 1} times, the last with {said}; push again once GitHub"
        " answers"
    )


def cancelled(runs: Iterable[Run], titles: Container[str]) -> list[str]:
    return [
        f"run {run['databaseId']} of {run['workflowName']}"
        for run in runs
        if run["status"] != ENDED and run["workflowName"] in titles
    ]


def problems(root: Path, tips: Iterable[str]) -> list[str]:
    try:
        titles = {title for tip in tips for title in started(root, tip)}
        lost = cancelled(latest(root), titles) if titles else []
    except Unknown as error:
        return [
            "This push waits, because whether it would cancel a run that has not ended is unknown:"
            f" {error}."
        ]
    if not lost:
        return []
    return [
        f"This push waits, because it would cancel {', '.join(lost)}: it starts the workflow again,"
        " GitHub then stops the run that has not ended, and what that run had yet to show is lost."
        " Push again once it has ended."
    ]
