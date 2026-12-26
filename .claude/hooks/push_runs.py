import importlib
import json
import subprocess
import sys
import time
from collections.abc import Iterable
from pathlib import Path

import red_runs
import rules

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))
TRIGGERS = importlib.import_module("workflow_triggers")
FOLDER = ".github/workflows"
ENDED = "completed"
LISTED = "20"
ASKING_SECONDS = 10
DELAYS = (1, 2)


class Unanswered(RuntimeError):
    pass


def starts(root: Path, tip: str) -> bool:
    path = f"{FOLDER}/{red_runs.DELTAHDL}"
    if not rules.git(root, "ls-tree", "--name-only", tip, path):
        return False
    names = rules.git_names(
        root, "diff", *red_runs.NAMES, f"origin/{red_runs.MAIN}", tip, "--"
    )
    _, push = TRIGGERS.push_filter(rules.git(root, "show", f"{tip}:{path}"), path)
    return bool(TRIGGERS.watched(push, red_runs.MAIN, names))


def ask(root: Path) -> list[str]:
    done = subprocess.run(
        ["gh", "run", "list", "--workflow", red_runs.DELTAHDL, "--branch", red_runs.MAIN,
         "--limit", LISTED, "--json", "databaseId,status"],
        cwd=root, capture_output=True, text=True, check=False, timeout=ASKING_SECONDS,
    )
    if done.returncode != 0:
        raise ValueError(f"exit status {done.returncode}: {done.stderr.strip()[:300]}")
    return [str(run["databaseId"]) for run in json.loads(done.stdout) if run["status"] != ENDED]


def unended(root: Path) -> list[str]:
    said = ""
    for delay in (*DELAYS, None):
        try:
            return ask(root)
        except (OSError, subprocess.TimeoutExpired, ValueError) as error:
            said = f"{type(error).__name__}: {error}"
        if delay is not None:
            time.sleep(delay)
    raise Unanswered(f"gh run list failed {len(DELAYS) + 1} times, the last with {said}")


def problems(root: Path, tips: Iterable[str]) -> list[str]:
    if not any(starts(root, tip) for tip in tips):
        return []
    try:
        going = unended(root)
    except Unanswered as error:
        return [
            f"This push would start {red_runs.DELTAHDL}, and whether a run of it is going is"
            f" unknown ({error}), so it waits: push again once GitHub answers."
        ]
    if not going and not red_runs.deltahdl_runs(root):
        return []
    shown = f"run {', '.join(going)} of it" if going else "the run of the last push"
    return [
        f"This push would start {red_runs.DELTAHDL}, and {shown} has not ended. No push that"
        " starts it goes out before then: push again once it has ended."
    ]
