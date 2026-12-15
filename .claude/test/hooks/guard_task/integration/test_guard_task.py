import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import guard_task


@pytest.fixture(name="task")
def fixture_task(run_hook: Callable[..., str], scratch: Path) -> Callable[..., str]:
    def run(number: str, status: str, **more: Any) -> str:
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
        ([("3", "completed"), ("3", "deleted")], ""),
        ([("3", "in_progress")], ""),
        ([("", "completed")], ""),
        ([], ""),
    ],
)
def test_the_turn_is_held_open_while_a_finished_task_is_listed(
    task: Callable[..., str],
    run_hook: Callable[..., str],
    scratch: Path,
    steps: list[tuple[str, str]],
    held: str,
) -> None:
    for number, status in steps:
        task(number, status)
    printed = run_hook("guard_task.py", {"scratchpad_dir": str(scratch)}, "hook-stop")
    assert (held in printed) if held else (printed == "")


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
