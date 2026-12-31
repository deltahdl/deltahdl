import re
from pathlib import Path

import commit_files
import github
import guard_task
import red_runs
import rules
import started_issues

ASKED = "started_label_asked.txt"
SETTLES = re.compile(r"\bgh +issue +(?:close|reopen)\b")
LABEL = started_issues.STARTED_LABEL
PUT_ON = (
    f"The label '{LABEL}' is now on {{issues}}, since files were changed for it. Until it is closed"
    " it comes before everything not started."
)
TAKEN_OFF = f"The label '{LABEL}' is taken off {{issues}}, closed on GitHub."
UNDONE = (
    f"The label '{LABEL}' is not up to date. {{error}} The next call tries again to put it on an"
    " issue that files were changed for. When an issue was just closed, take it off yourself with"
    f" gh issue edit <number> --remove-label '{LABEL}'."
)


def asked_path(data: rules.Event) -> Path | None:
    stamps = rules.stamp_dir(data)
    return stamps / ASKED if stamps else None


def edit(root: Path, how: str, issues: list[str]) -> None:
    def ask() -> None:
        done = github.gh(root, "issue", "edit", *issues, how, LABEL)
        if done.returncode:
            raise github.failed(done)

    github.until_told(ask)


def worked_on(data: rules.Event, root: Path) -> list[str]:
    begun = [task.subject for task in guard_task.open_tasks(data).values() if task.begun]
    titled = guard_task.ISSUE.findall("\n".join(begun))
    changed = titled if titled and commit_files.status_paths(root, ".") else []
    unsent = rules.git(root, "log", "--format=%B", f"origin/{red_runs.MAIN}..HEAD")
    return list(dict.fromkeys([*changed, *started_issues.REFS.findall(unsent)]))


def put_on(data: rules.Event, root: Path) -> list[str]:
    place = asked_path(data)
    known = place.read_text().split() if place and place.is_file() else []
    fresh = [issue for issue in worked_on(data, root) if issue not in known]
    if not fresh:
        return []
    bare = [
        issue
        for issue, answer in started_issues.answers(root, fresh).items()
        if answer is not None
        and answer["state"] == started_issues.OPEN
        and LABEL not in started_issues.labels(answer)
    ]
    if bare:
        edit(root, "--add-label", bare)
    if place:
        place.parent.mkdir(parents=True, exist_ok=True)
        place.write_text("\n".join([*known, *fresh]))
    return [PUT_ON.format(issues=guard_task.describe(bare))] if bare else []


def take_off(data: rules.Event, root: Path) -> list[str]:
    place = asked_path(data)
    if place:
        place.unlink(missing_ok=True)
    closed = started_issues.with_label(root, LABEL, started_issues.CLOSED)
    left = [str(issue["number"]) for issue in closed]
    if not left:
        return []
    edit(root, "--remove-label", left)
    return [TAKEN_OFF.format(issues=guard_task.describe(left))]


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    root, told = rules.project_dir(data).resolve(), list[str]()
    try:
        if SETTLES.search(str((data.get("tool_input") or {}).get("command"))):
            told += take_off(data, root)
        told += put_on(data, root)
    except github.Unanswered as error:
        told.append(UNDONE.format(error=error))
    if told:
        rules.emit_context("PostToolUse", told)


if __name__ == "__main__":
    main()
