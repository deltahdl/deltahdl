import json
import subprocess
import sys
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

import pytest

import guard_task

HOOK = Path(__file__).resolve().parents[4] / "hooks/guard_task.py"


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


@pytest.mark.usefixtures("ci_runs")
def test_the_turn_ends_while_ci_runs_whatever_is_listed(
    task: Callable[..., str], run_hook: Callable[..., str], scratch: Path
) -> None:
    task("3", "completed")
    assert run_hook("guard_task.py", {"scratchpad_dir": str(scratch)}, "hook-stop") == ""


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
