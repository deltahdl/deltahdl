from collections.abc import Iterable
from pathlib import Path

import github
import red_runs
import rules
import workflow_triggers

FOLDER = ".github/workflows"


def starts(root: Path, tip: str) -> bool:
    path = f"{FOLDER}/{red_runs.DELTAHDL}"
    if not rules.git(root, "ls-tree", "--name-only", tip, path):
        return False
    names = rules.git_names(
        root, "diff", *red_runs.NAMES, f"origin/{red_runs.MAIN}", tip, "--"
    )
    _, push = workflow_triggers.push_filter(rules.git(root, "show", f"{tip}:{path}"), path)
    return bool(workflow_triggers.watched(push, red_runs.MAIN, names))


def problems(root: Path, tips: Iterable[str]) -> list[str]:
    if not any(starts(root, tip) for tip in tips):
        return []
    try:
        runs = red_runs.listed(root)
    except github.Unanswered as error:
        return [
            f"This push would start {red_runs.DELTAHDL}, and whether a run of it is going is"
            f" unknown: {error}"
        ]
    going = ", ".join(str(run.number) for run in red_runs.going(runs))
    if not going and red_runs.begun(root, runs):
        return []
    said = (
        f"run {going} of it has not ended"
        if going
        else "GitHub lists no run of the last push yet"
    )
    return [
        f"This push would start {red_runs.DELTAHDL}, and {said}. No push that starts it goes out"
        " before the run of the last one has ended: push again then."
    ]
