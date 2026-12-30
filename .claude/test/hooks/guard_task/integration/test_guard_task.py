import json
import subprocess
import sys
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

import pytest

import guard_task
import rules

HOOK = Path(__file__).resolve().parents[4] / "hooks/guard_task.py"
UNIT = "assert-coverage-unit-tests"


@pytest.fixture(name="task")
def fixture_task(run_hook: Callable[..., str], scratch: Path) -> Callable[..., str]:
    def run(number: str, status: str | None, **more: Any) -> str:
        event = {
            "scratchpad_dir": str(scratch),
            "tool_input": {"taskId": number, "status": status},
            **more,
        }
        return run_hook("guard_task.py", event, "hook-post")

    return run


def test_a_finished_task_is_to_be_deleted(task: Callable[..., str]) -> None:
    assert "Now delete it: call TaskUpdate on #3" in task("3", "completed")


@pytest.mark.parametrize(
    ("steps", "held"),
    [
        ([("3", "completed")], "Task #3 is marked"),
        ([("3", "completed"), ("4", "completed")], "Task #3, #4 is marked"),
        ([("10", "completed"), ("9", "completed")], "Task #9, #10 is marked"),
        ([("3", "completed"), ("3", "deleted")], ""),
        ([("3", "deleted"), ("3", "completed")], ""),
        ([("3", "completed"), ("4", "completed"), ("3", "deleted")], "Task #4 is marked"),
        ([("3", "completed"), ("3", "in_progress")], ""),
        ([("3", "completed"), ("3", "pending")], ""),
        (
            [("3", "completed"), ("3", "in_progress"), ("3", "completed")],
            "Task #3 is marked",
        ),
        ([("3", "completed"), ("3", None)], "Task #3 is marked"),
        ([("3", "in_progress")], ""),
        ([("", "completed")], ""),
        ([], ""),
    ],
)
@pytest.mark.usefixtures("repository")
def test_the_turn_is_held_open_while_a_finished_task_is_listed(
    task: Callable[..., str],
    run_hook: Callable[..., str],
    scratch: Path,
    steps: list[tuple[str, str | None]],
    held: str,
) -> None:
    for number, status in steps:
        task(number, status)
    printed = run_hook("guard_task.py", {"scratchpad_dir": str(scratch)}, "hook-stop")
    assert (held in printed) if held else (printed == "")


@pytest.mark.usefixtures("deltahdl_runs")
def test_the_turn_ends_while_deltahdl_yml_runs_whatever_is_listed(
    task: Callable[..., str], run_hook: Callable[..., str], scratch: Path
) -> None:
    task("3", "completed")
    assert run_hook("guard_task.py", {"scratchpad_dir": str(scratch)}, "hook-stop") == ""


@pytest.fixture(name="ended")
def fixture_ended(
    run_hook: Callable[..., str], scratch: Path, repository: Path
) -> Callable[[str], str]:
    def run(notes: str) -> str:
        (scratch / rules.PUSH_STATE).write_text(notes)
        event = {"scratchpad_dir": str(scratch), "cwd": str(repository)}
        printed = run_hook("guard_task.py", event, "hook-stop")
        return str(json.loads(printed)["reason"]) if printed else ""

    return run


def test_the_turn_is_held_open_while_a_note_holds_a_finding(
    ended: Callable[[str], str], scratch: Path
) -> None:
    told = ended("In hand: #5\n- To file: a slice crashes\nNext: #6")
    asked = rules.FILE_NOW.format(where=scratch / rules.PUSH_STATE)
    assert told == f"{asked}\n\n- To file: a slice crashes"


def test_a_note_and_a_finished_task_hold_the_turn_together(
    task: Callable[..., str], ended: Callable[[str], str]
) -> None:
    task("3", "completed")
    first, *_, last = ended("To file: a slice crashes").split("\n\n")
    assert (first[:17], last) == ("Task #3 is marked", "To file: a slice crashes")


def test_the_turn_ends_while_no_note_holds_a_finding(ended: Callable[[str], str]) -> None:
    assert ended("In hand: #5\nNext: #6") == ""


@pytest.mark.parametrize(
    ("workflow", "holds"), [("claude_hooks.yml", True), ("deltahdl.yml", False)]
)
def test_a_note_holds_the_turn_until_deltahdl_yml_runs(
    ended: Callable[[str], str], runs: Callable[..., None], workflow: str, holds: bool
) -> None:
    runs((workflow, None))
    assert bool(ended("To file: a slice crashes")) is holds


@pytest.mark.usefixtures("github_is_down")
@pytest.mark.parametrize(("status", "told"), [("completed", True), ("in_progress", False)])
def test_a_turn_ends_with_a_report_when_github_does_not_say_whether_a_run_goes(
    task: Callable[..., str], run_hook: Callable[..., str], scratch: Path, status: str, told: bool
) -> None:
    task("3", status)
    printed = run_hook("guard_task.py", {"scratchpad_dir": str(scratch)}, "hook-stop")
    assert printed.startswith('{"systemMessage": "GitHub did not say') is told


def test_an_agents_task_is_not_recorded(task: Callable[..., str]) -> None:
    assert task("3", "completed", agent_id="a1") == ""


@pytest.mark.parametrize(("status", "told"), [("completed", True), ("deleted", False)])
def test_a_task_that_cannot_be_recorded_is_reported(
    task: Callable[..., str], status: str, told: bool
) -> None:
    assert (
        json.dumps(guard_task.NO_SCRATCHPAD)[1:-1] in task("3", status, scratchpad_dir=None)
    ) is told


def test_a_turn_whose_tasks_cannot_be_checked_is_reported(run_hook: Callable[..., str]) -> None:
    assert json.loads(run_hook("guard_task.py", {}, "hook-stop")) == {
        "systemMessage": guard_task.NO_SCRATCHPAD
    }


def test_the_task_hook_names_what_it_takes(run_hook: Callable[..., str]) -> None:
    with pytest.raises(SystemExit, match="usage: guard_task.py"):
        run_hook("guard_task.py", {}, "other")


@pytest.fixture(name="at_once")
def fixture_at_once(scratch: Path) -> Callable[..., set[int]]:
    def update(told: tuple[str, str]) -> int:
        event = {
            "scratchpad_dir": str(scratch),
            "tool_input": {"taskId": told[0], "status": told[1]},
        }
        command = [sys.executable, str(HOOK), "hook-post"]
        return subprocess.run(
            command, input=json.dumps(event), capture_output=True, text=True, check=False
        ).returncode

    def run(updates: list[tuple[str, str]]) -> set[int]:
        with ThreadPoolExecutor(max_workers=len(updates)) as pool:
            return set(pool.map(update, updates))

    return run


@pytest.fixture(name="deleted")
def fixture_deleted(answer: Callable[..., dict[str, Any]]) -> Callable[[], list[str]]:
    def run() -> list[str]:
        event = {"tool_name": "TaskUpdate", "tool_input": {"taskId": "1", "status": "deleted"}}
        told = answer("guard_task.py", event, "hook-post").get("additionalContext", "")
        return [each for each in told.split("\n\n") if each]

    return run


@pytest.fixture(name="start")
def fixture_start(
    answer: Callable[..., dict[str, Any]], listed: Callable[..., None]
) -> Callable[..., list[str]]:
    def run(first: str, number: str, status: str = "in_progress", **more: Any) -> list[str]:
        listed(1, "Mend #5", first)
        listed(2, "Mend #6", "pending", (1,))
        event = {"tool_input": {"taskId": number, "status": status}, **more}
        said = answer("guard_task.py", event, "hook-pre")
        told = str(said.get("permissionDecisionReason", "")).splitlines()
        return [each.partition(", ")[0] for each in told]

    return run


@pytest.mark.parametrize(
    ("first", "asked", "expected"),
    [
        ("pending", ("2", "in_progress"), ["Task #2 is blocked by #1"]),
        (
            "in_progress",
            ("2", "in_progress"),
            ["Task #1 is in progress", "Task #2 is blocked by #1"],
        ),
        ("in_progress", ("9", "in_progress"), ["Task #1 is in progress"]),
        ("pending", ("1", "in_progress"), []),
        ("in_progress", ("1", "in_progress"), []),
        ("in_progress", ("2", "pending"), []),
        ("completed", ("2", "in_progress"), []),
    ],
)
def test_a_task_is_started_alone_and_in_its_turn(
    start: Callable[..., list[str]], first: str, asked: tuple[str, str], expected: list[str]
) -> None:
    assert start(first, *asked) == expected


def test_an_agent_starts_the_tasks_of_its_own_list(start: Callable[..., list[str]]) -> None:
    assert start("in_progress", "2", agent_id="a1") == []


@pytest.mark.parametrize(("after", "told"), [((), True), ((1,), False)])
def test_a_new_task_is_to_be_put_in_line(
    run_hook: Callable[..., str], listed: Callable[..., None], after: tuple[int, ...], told: bool
) -> None:
    listed(1, "Task #1 · Mend #5")
    listed(2, "Task #2 · Mend #6", "pending", after)
    event = {"tool_name": "TaskCreate", "tool_input": {"subject": "Mend #6"}}
    printed = run_hook("guard_task.py", event, "hook-post")
    assert ("#1, #2 could each come first" in printed, bool(printed)) == (told, told)


@pytest.mark.parametrize(
    ("given", "titles", "expected"),
    [
        ({}, ("Task #1 · Mend #5", "Mend #6"), "#2"),
        ({}, ("Mend #5", "Task #3 · Mend #6"), "#1, #2"),
        ({}, ("Task #1 · Mend #5", "Task #2 · Mend #6"), ""),
        ({"taskId": "2"}, ("Mend #5", "Mend #6"), "#2"),
        ({"taskId": "2"}, ("Mend #5", "Task #2 · Mend #6"), ""),
    ],
)
def test_a_title_is_to_begin_with_the_number_of_its_task(
    answer: Callable[..., dict[str, Any]], listed: Callable[..., None],
    given: dict[str, str], titles: tuple[str, str], expected: str,
) -> None:
    listed(1, titles[0])
    listed(2, titles[1], "pending", (1,))
    event = {
        "tool_name": "TaskUpdate" if given else "TaskCreate",
        "tool_input": {"subject": titles[1], **given},
    }
    told = answer("guard_task.py", event, "hook-post").get("additionalContext", "")
    assert told.partition("Rename ")[2].partition(" with TaskUpdate")[0] == expected


def test_the_number_a_title_begins_with_is_no_issue(listed: Callable[..., None]) -> None:
    listed(2, "Task #2 · Mend #5")
    task = guard_task.open_tasks({"session_id": "a-session"})[2]
    assert (task.subject, guard_task.ISSUE.findall(task.text)) == ("Mend #5", ["5"])


@pytest.mark.usefixtures("repository")
@pytest.mark.parametrize(
    ("states", "expected"),
    [
        (("OPEN", "OPEN"), []),
        (("OPEN", "CLOSED"), ["task #3 names #6."]),
        (("CLOSED", None), ["task #2 names #5; task #3 names #6."]),
    ],
)
def test_a_deletion_names_the_next_task_and_the_issues_that_are_closed(
    deleted: Callable[[], list[str]], listed: Callable[..., None],
    program: Callable[[str, str], Path], states: tuple[str, str | None], expected: list[str],
) -> None:
    listed(2, "Mend #5", "pending", (1,))
    listed(3, "Mend #6", "pending", (2,))
    said = {
        f"i{number}": state and {"state": state}
        for number, state in zip((5, 6), states, strict=True)
    }
    program("gh", f"print({json.dumps(json.dumps({'data': {'repository': said}}))})")
    told = deleted()
    stale = [each.partition("still name: ")[2].partition(" Take")[0] for each in told[1:]]
    assert (told[0], stale) == ("Next in the task list is #2 (Mend #5).", expected)


@pytest.mark.usefixtures("repository")
def test_issues_github_says_nothing_of_are_reported_as_unchecked(
    deleted: Callable[[], list[str]], listed: Callable[..., None],
    program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch,
) -> None:
    listed(2, "Mend #5", "pending", (1,))
    program("gh", "sys.exit('no network')")
    monkeypatch.setattr(time, "sleep", lambda seconds: None)
    assert deleted()[1].endswith("name are not checked either.")


@pytest.mark.usefixtures("repository")
@pytest.mark.parametrize(
    ("left", "expected"),
    [
        ([], []),
        ([2], ["Next in the task list is #2 (Look around)."]),
        ([2, 3], [guard_task.FORK.format(tasks="#2, #3", place="first")]),
    ],
)
def test_a_deletion_asks_github_nothing_when_no_task_names_an_issue(
    deleted: Callable[[], list[str]], listed: Callable[..., None], left: list[int],
    expected: list[str],
) -> None:
    for number in left:
        listed(number, "Look around", "pending", (1,))
    assert deleted() == expected


def test_a_task_deleted_meanwhile_is_no_task(tmp_path: Path) -> None:
    assert guard_task.read(tmp_path / "3.json") is None


@pytest.fixture(name="half_written")
def fixture_half_written(tmp_path: Path) -> Path:
    path = tmp_path / "3.json"
    path.write_text('{"id":')
    return path


def test_a_task_being_written_is_read_once_it_is_whole(
    half_written: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(time, "sleep", lambda seconds: half_written.write_text('{"id": "3"}'))
    assert guard_task.read(half_written) == {"id": "3"}


def test_a_task_that_stays_unreadable_is_an_error(
    half_written: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(time, "sleep", lambda seconds: None)
    with pytest.raises(json.JSONDecodeError):
        guard_task.read(half_written)


NUMBERS = [str(number) for number in range(1, 9)]


@pytest.mark.parametrize(
    ("batches", "held"),
    [
        (
            [[(number, status) for status in ("completed", "deleted") for number in NUMBERS]],
            "",
        ),
        ([[(number, "completed") for number in NUMBERS]], "Task #1, #2, #3, #4, #5, #6, #7, #8 is"),
        (
            [
                [(number, "completed") for number in NUMBERS],
                [(number, "deleted") for number in NUMBERS],
            ],
            "",
        ),
    ],
)
@pytest.mark.usefixtures("repository")
def test_updates_made_at_once_are_all_recorded(
    at_once: Callable[..., set[int]],
    run_hook: Callable[..., str],
    scratch: Path,
    batches: list[list[tuple[str, str]]],
    held: str,
) -> None:
    ended = [at_once(batch) for batch in batches]
    printed = run_hook("guard_task.py", {"scratchpad_dir": str(scratch)}, "hook-stop")
    assert (ended, held in printed, bool(printed)) == ([{0}] * len(batches), True, bool(held))


@pytest.fixture(name="refused")
def fixture_refused(answer: Callable[..., dict[str, Any]]) -> Callable[..., str]:
    def ask(given: dict[str, Any], **more: Any) -> str:
        said = answer("guard_task.py", {"tool_input": given, **more}, "hook-pre")
        told = str(said.get("permissionDecisionReason", ""))
        return told.partition("This task names ")[2].partition(", and a task holds")[0]

    return ask


@pytest.fixture(name="labels")
def fixture_labels(program: Callable[[str, str], Path]) -> Callable[..., None]:
    def leave(*given: str | None) -> None:
        said = {
            f"i{number}": issue("OPEN", label) if label else None
            for number, label in enumerate(given, 5)
        }
        program("gh", f"print({json.dumps(json.dumps({'data': {'repository': said}}))})")

    return leave


@pytest.fixture()
def gaps(labels: Callable[..., None]) -> None:
    labels(UNIT, UNIT, UNIT)


@pytest.mark.usefixtures("repository", "gaps")
@pytest.mark.parametrize(
    ("subject", "about", "expected"),
    [
        ("Mend #5", "", ""),
        ("Mend #5", "It is #5 again.", ""),
        ("Mend #5", "Task #6 follows.", ""),
        ("Mend #5 and #6", "", "#5, #6"),
        ("Mend #5", "It mends #6 too.", "#5, #6"),
        ("Task #3 · Mend #5 and #6", "", "#5, #6"),
        ("Mend #5 and #6", "They change main.cpp.", "#5, #6"),
        ("Mend #5 and #6", "Shared code: none.", "#5, #6"),
        ("Mend #5 and #6", "Shared code: gone.cpp.", "#5, #6"),
        ("Mend #5 and #6", "Shared code: ain.cpp.", "#5, #6"),
        ("Mend #5 and #6", "Shared code: CMakeLists.txt.", "#5, #6"),
        ("Mend #5 and #6", "Shared code: README.md.", "#5, #6"),
        ("Mend #5 and #6", "Shared code: the binder. See main.cpp.", "#5, #6"),
        ("Mend #5 and #6", "Shared code: main.cpp.", ""),
        ("Mend #5 and #6", "Shared code: `src/main.cpp`", ""),
        ("Mend #5 and #6", "Shared code: gone.cpp and\nmain.cpp. One push.", ""),
        ("Mend #5, #6 and #7", "Shared code: test_main.cpp.", ""),
        ("Close #5 and #6", "", ""),
        ("Task #3 · Close #5 and #6", "", ""),
        ("Closely mend #5 and #6", "", "#5, #6"),
    ],
)
def test_coverage_issues_share_a_task_only_when_they_share_code(
    refused: Callable[..., str], subject: str, about: str, expected: str
) -> None:
    assert refused({"subject": subject, "description": about}) == expected


@pytest.mark.usefixtures("repository")
@pytest.mark.parametrize(
    ("given", "expected"),
    [
        ((UNIT, UNIT), ""),
        ((UNIT, "assert-coverage-integration-tests"), ""),
        ((UNIT, "bug"), "#5, #6"),
        (("bug", "bug"), "#5, #6"),
        ((UNIT, "assert-coverage-e2e-tests"), "#5, #6"),
        ((UNIT, None), "#5, #6"),
    ],
)
def test_only_coverage_issues_share_a_task(
    refused: Callable[..., str], labels: Callable[..., None], given: tuple[str | None, ...],
    expected: str,
) -> None:
    labels(*given)
    task = {"subject": "Mend #5 and #6", "description": "Shared code: main.cpp."}
    assert refused(task) == expected


@pytest.mark.usefixtures("repository")
def test_a_batch_waits_while_github_does_not_name_its_labels(
    answer: Callable[..., dict[str, Any]], program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(time, "sleep", lambda _: None)
    program("gh", "sys.exit('no network')")
    task = {"subject": "Mend #5 and #6", "description": "Shared code: main.cpp."}
    said = answer("guard_task.py", {"tool_input": task}, "hook-pre")
    assert said["permissionDecisionReason"].startswith("GitHub did not say")


@pytest.mark.usefixtures("repository", "gaps")
@pytest.mark.parametrize(
    ("given", "expected"),
    [
        ({"subject": "Mend #5 and #6"}, "#5, #6"),
        ({"description": "It mends #6 too."}, "#5, #6"),
        ({"description": "It mends #6 too. Shared code: main.cpp."}, ""),
        ({"subject": "Mend #5 and #6", "status": "completed"}, ""),
        ({"subject": "Mend #5 and #6", "status": "deleted"}, ""),
        ({"status": "pending"}, ""),
    ],
)
def test_a_changed_task_is_judged_by_all_it_will_say(
    refused: Callable[..., str], listed: Callable[..., None], given: dict[str, str], expected: str
) -> None:
    listed(1, "Mend #5", "pending")
    assert refused({"taskId": "1", **given}) == expected


@pytest.mark.usefixtures("repository", "gaps")
def test_a_batch_that_names_its_code_takes_another_issue_in(
    refused: Callable[..., str], listed: Callable[..., None]
) -> None:
    listed(1, "Mend #5", "pending", (), "Shared code: main.cpp.")
    assert refused({"taskId": "1", "subject": "Mend #5 and #6"}) == ""


def test_an_agents_own_task_may_name_any_issues(refused: Callable[..., str]) -> None:
    assert refused({"subject": "Read #5 and #6"}, agent_id="a1") == ""


@pytest.fixture(name="settle")
def fixture_settle(
    answer: Callable[..., dict[str, Any]], listed: Callable[..., None],
    program: Callable[[str, str], Path],
) -> Callable[..., str]:
    def ask(given: dict[str, str], answers: dict[str, Any], **more: Any) -> str:
        listed(1, "Task #1 · Mend #5 and #6")
        listed(2, "Task #2 · Mend #6", "pending", (1,))
        listed(3, "Task #3 · Look around", "pending", (2,))
        listed(4, "Task #4 · Mend #7", "completed")
        said = {"data": {"repository": {f"i{issue}": told for issue, told in answers.items()}}}
        program("gh", f"print({json.dumps(json.dumps(said))})" if answers else "sys.exit('off')")
        told = answer("guard_task.py", {"tool_input": given, **more}, "hook-pre")
        return str(told.get("permissionDecisionReason", ""))

    return ask


def issue(
    state: str, label: str = "bug", blockers: tuple[dict[str, Any], ...] = ()
) -> dict[str, Any]:
    return {
        "state": state,
        "labels": {"nodes": [{"name": label}]},
        "blockedBy": {"nodes": [*blockers]},
    }


@pytest.fixture()
def begun(repository: Path, git: Callable[..., str]) -> None:
    said = "Mend it\n\nRefs #5\nRefs #6"
    git(repository, "commit", "--quiet", "--allow-empty", "--message", said)


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("given", "answers", "expected"),
    [
        ({"taskId": "1", "status": "completed"}, ("OPEN", "OPEN"), "#5, #6"),
        ({"taskId": "1", "status": "completed"}, ("OPEN", "CLOSED"), "#5"),
        ({"taskId": "1", "status": "completed"}, ("CLOSED", "OPEN"), "#6"),
        ({"taskId": "1", "status": "completed"}, ("CLOSED", "CLOSED"), ""),
        ({"taskId": "1", "status": "completed", "subject": "Mend"}, ("OPEN", "OPEN"), "#5, #6"),
        ({"taskId": "1", "status": "deleted"}, ("OPEN", "OPEN"), "#5"),
        ({"taskId": "1", "status": "deleted"}, ("CLOSED", "OPEN"), ""),
        ({"taskId": "1", "subject": "Task #1 · Mend #6"}, ("OPEN", "OPEN"), "#5"),
        ({"taskId": "1", "subject": "Task #1 · Mend #5"}, ("OPEN", "OPEN"), ""),
        ({"taskId": "1", "subject": "Task #1 · Mend #6"}, ("CLOSED", "OPEN"), ""),
        ({"taskId": "1", "status": "pending"}, ("OPEN", "OPEN"), ""),
        ({"taskId": "1", "description": "It waits."}, ("OPEN", "OPEN"), ""),
        ({"taskId": "2", "status": "completed"}, ("OPEN", "OPEN"), "#6"),
        ({"taskId": "2", "status": "deleted"}, ("OPEN", "OPEN"), ""),
    ],
)
def test_a_task_ends_only_once_its_issues_are_closed(
    settle: Callable[..., str], given: dict[str, str], answers: tuple[str, str], expected: str
) -> None:
    asked = {"5": issue(answers[0]), "6": issue(answers[1])}
    told = settle(given, asked)
    assert told.partition("title names ")[2].partition(", which GitHub")[0] == expected


@pytest.mark.usefixtures("repository")
@pytest.mark.parametrize(
    "given",
    [{"taskId": "1", "status": "deleted"}, {"taskId": "1", "subject": "Task #1 · Mend #6"}],
)
def test_a_task_whose_issue_no_commit_names_may_leave_the_list(
    settle: Callable[..., str], given: dict[str, str]
) -> None:
    assert settle(given, {"5": issue("OPEN")}) == ""


@pytest.mark.usefixtures("repository")
def test_a_task_whose_issue_no_commit_names_is_not_completed(settle: Callable[..., str]) -> None:
    told = settle(
        {"taskId": "1", "status": "completed"}, {"5": issue("OPEN"), "6": issue("CLOSED")}
    )
    assert told.startswith("Task #1 is not finished: its title names #5,")


@pytest.mark.usefixtures("repository")
@pytest.mark.parametrize(
    "waits",
    [
        None,
        issue("OPEN", "needs decision"),
        issue("OPEN", "bug", (issue("OPEN", "needs decision"),)),
    ],
)
def test_an_issue_that_is_gone_or_waits_for_a_person_holds_no_task(
    settle: Callable[..., str], waits: dict[str, Any] | None
) -> None:
    answers = {"5": waits, "6": issue("CLOSED")}
    assert settle({"taskId": "1", "status": "completed"}, answers) == ""


@pytest.mark.usefixtures("repository")
@pytest.mark.parametrize(
    ("given", "more"),
    [
        ({"taskId": "3", "status": "completed"}, {}),
        ({"taskId": "3", "status": "deleted"}, {}),
        ({"taskId": "4", "status": "deleted"}, {}),
        ({"taskId": "9", "status": "completed"}, {}),
        ({"subject": "Mend #8"}, {}),
        ({"taskId": "1", "status": "completed"}, {"agent_id": "a1"}),
    ],
)
def test_github_is_not_asked_where_no_issue_can_hold_the_task(
    settle: Callable[..., str], given: dict[str, str], more: dict[str, str]
) -> None:
    assert settle(given, {}, **more) == ""


@pytest.mark.usefixtures("repository")
def test_a_task_does_not_end_while_github_does_not_answer(
    settle: Callable[..., str], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(time, "sleep", lambda seconds: None)
    told = settle({"taskId": "1", "status": "completed"}, {})
    assert told.endswith("Until it does, task #1 stays as it is.")
