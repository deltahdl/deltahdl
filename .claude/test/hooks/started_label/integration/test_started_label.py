import json
import time
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

LABEL = "already started"
CLOSE = "gh issue close 70 --reason completed"
GH = """
import re
path = PATH
held, words = json.load(open(path)), sys.argv[1:]
issues = held["issues"]
held["calls"] += 1
failing = words[0] == held["down"]
if words[:2] == ["issue", "edit"] and not failing:
    *numbers, how, label = words[2:]
    for number in numbers:
        kept = [each for each in issues[number]["labels"] if each != label]
        issues[number]["labels"] = kept + [label] * (how == "--add-label")
json.dump(held, open(path, "w"))
if failing:
    sys.exit("no network")
if words[:2] == ["issue", "edit"]:
    sys.exit()


def told(number):
    labels = {"nodes": [{"name": label} for label in issues[number]["labels"]]}
    state = issues[number]["state"]
    blockers = {"nodes": [], "pageInfo": {"hasNextPage": False}}
    return {"number": int(number), "state": state, "labels": labels, "blockedBy": blockers}


asked = re.findall(r"issue\\(number: (\\d+)\\)", words[-1])
found = {f"i{number}": told(number) if number in issues else None for number in asked}
closed = [number for number in issues if issues[number]["state"] == "CLOSED"]
found["issues"] = {
    "nodes": [told(number) for number in closed if "already started" in issues[number]["labels"]],
    "pageInfo": {"hasNextPage": False, "endCursor": None},
}
errors = [{"type": "NOT_FOUND"} for each in found.values() if each is None]
print(json.dumps({"data": {"repository": found}, "errors": errors}))
"""


@pytest.fixture(name="tracker")
def fixture_tracker(
    tmp_path: Path, program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch
) -> SimpleNamespace:
    path = tmp_path / "issues.json"
    program("gh", GH.replace("PATH", repr(str(path))))
    monkeypatch.setattr(time, "sleep", lambda seconds: None)

    def read() -> dict[str, Any]:
        held: dict[str, Any] = json.loads(path.read_text())
        return held

    def leave(number: int, *labels: str, state: str = "OPEN") -> None:
        held = read()
        held["issues"][str(number)] = {"state": state, "labels": list(labels)}
        path.write_text(json.dumps(held))

    def fail(down: str) -> None:
        path.write_text(json.dumps({**read(), "down": down}))

    path.write_text(json.dumps({"calls": 0, "down": "", "issues": {}}))
    leave(70, "§7")
    return SimpleNamespace(
        leave=leave,
        fail=fail,
        labels=lambda number: read()["issues"][str(number)]["labels"],
        calls=lambda: read()["calls"],
    )


@pytest.fixture(name="after")
def fixture_after(
    answer: Callable[..., dict[str, Any]], tracker: SimpleNamespace, repository: Path,
    scratch: Path,
) -> Callable[..., str]:
    def run(command: str = "ls", down: str = "", **more: Any) -> str:
        event = {
            "tool_name": "Bash",
            "tool_input": {"command": command},
            "cwd": str(repository),
            "scratchpad_dir": str(scratch),
            **more,
        }
        tracker.fail(down)
        return str(answer("started_label.py", event).get("additionalContext", ""))

    return run


@pytest.fixture()
def mending(listed: Callable[..., None], repository: Path) -> None:
    listed(1, "Task #1 · Mend it (#70)")
    (repository / "README.md").write_text("Changed.\n")


@pytest.mark.usefixtures("mending")
def test_an_issue_gets_the_label_once_a_file_is_changed_for_it(
    after: Callable[..., str], tracker: SimpleNamespace
) -> None:
    said = after()
    assert (tracker.labels(70), f"The label '{LABEL}' is now on #70" in said) == (
        ["§7", LABEL], True
    )


def test_an_issue_gets_no_label_while_nothing_is_changed(
    after: Callable[..., str], tracker: SimpleNamespace, listed: Callable[..., None]
) -> None:
    listed(1, "Task #1 · Mend #70")
    assert (after(), tracker.labels(70), tracker.calls()) == ("", ["§7"], 0)


@pytest.mark.usefixtures("mending")
def test_the_issue_of_a_task_not_in_progress_gets_no_label(
    after: Callable[..., str], tracker: SimpleNamespace, listed: Callable[..., None]
) -> None:
    listed(1, "Task #1 · Mend #70", "pending")
    assert (after(), tracker.labels(70)) == ("", ["§7"])


@pytest.mark.parametrize("pushed", [False, True])
def test_an_issue_that_a_commit_not_pushed_yet_names_gets_the_label(
    after: Callable[..., str], tracker: SimpleNamespace, repository: Path,
    git: Callable[..., str], pushed: bool,
) -> None:
    git(repository, "commit", "--quiet", "--allow-empty", "--message", "Mend it\n\nRefs #70")
    if pushed:
        git(repository, "push", "--quiet", "origin", "main")
    after()
    assert (LABEL in tracker.labels(70)) is not pushed


@pytest.mark.usefixtures("mending")
@pytest.mark.parametrize(("labels", "state"), [([LABEL], "OPEN"), (["§7"], "CLOSED")])
def test_an_issue_that_has_the_label_or_is_closed_does_not_get_it(
    after: Callable[..., str], tracker: SimpleNamespace, labels: list[str], state: str
) -> None:
    tracker.leave(70, *labels, state=state)
    assert (after(), tracker.labels(70)) == ("", labels)


def test_a_number_github_knows_no_issue_by_is_passed_over(
    after: Callable[..., str], tracker: SimpleNamespace, listed: Callable[..., None],
    repository: Path,
) -> None:
    listed(1, "Task #1 · Close #70 and #99")
    (repository / "README.md").write_text("Changed.\n")
    after()
    assert tracker.labels(70) == ["§7", LABEL]


@pytest.mark.usefixtures("mending")
@pytest.mark.parametrize(("more", "expected"), [({}, 0), ({"scratchpad_dir": ""}, 1)])
def test_github_is_asked_about_an_issue_once_where_there_is_a_place_to_note_it(
    after: Callable[..., str], tracker: SimpleNamespace, more: dict[str, str], expected: int
) -> None:
    after(**more)
    first = tracker.calls()
    after(**more)
    assert tracker.calls() - first == expected


@pytest.mark.parametrize("more", [{}, {"scratchpad_dir": ""}])
def test_every_closed_issue_loses_the_label_after_one_is_closed(
    after: Callable[..., str], tracker: SimpleNamespace, more: dict[str, str]
) -> None:
    tracker.leave(70, "§7", LABEL, state="CLOSED")
    tracker.leave(71, LABEL, state="CLOSED")
    tracker.leave(72, LABEL)
    said = after(CLOSE, **more)
    assert ([tracker.labels(number) for number in (70, 71, 72)], "#70, #71" in said) == (
        [["§7"], [], [LABEL]], True
    )


def test_nothing_is_said_when_no_closed_issue_has_the_label(after: Callable[..., str]) -> None:
    assert after(CLOSE) == ""


@pytest.mark.usefixtures("mending")
def test_an_issue_reopened_gets_the_label_again(
    after: Callable[..., str], tracker: SimpleNamespace
) -> None:
    after()
    found = []
    for state, command in (("CLOSED", CLOSE), ("OPEN", "gh issue reopen 70")):
        tracker.leave(70, *tracker.labels(70), state=state)
        after(command)
        found.append(tracker.labels(70))
    assert found == [["§7"], ["§7", LABEL]]


@pytest.mark.usefixtures("mending")
def test_a_call_of_an_agent_changes_no_label(
    after: Callable[..., str], tracker: SimpleNamespace
) -> None:
    assert (after(agent_id="a1"), tracker.calls()) == ("", 0)


@pytest.mark.usefixtures("mending")
@pytest.mark.parametrize("down", ["api", "issue"])
def test_a_label_github_did_not_take_is_told_and_put_on_after_the_next_call(
    after: Callable[..., str], tracker: SimpleNamespace, down: str
) -> None:
    told = f"The label '{LABEL}' is not up to date. GitHub did not say"
    said = after(down=down)
    missing = tracker.labels(70)
    after()
    assert (told in said, missing, tracker.labels(70)) == (True, ["§7"], ["§7", LABEL])
