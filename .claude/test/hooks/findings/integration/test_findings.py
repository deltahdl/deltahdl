from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import findings

COMMAND = "gh issue create --title 'A slice crashes'"


@pytest.fixture(name="file")
def fixture_file(
    answer: Callable[..., dict[str, Any]], repository: Path, git: Callable[..., str]
) -> Callable[..., str]:
    git(repository, "remote", "set-url", "origin", "git@github.com:deltahdl/deltahdl.git")

    def run(number: int, command: str = COMMAND, **more: str) -> str:
        event = {
            "tool_input": {"command": command},
            "tool_response": {"stdout": f"https://github.com/deltahdl/deltahdl/issues/{number}"},
            **more,
        }
        return str(answer("findings.py", event, "hook-record").get("additionalContext", ""))

    return run


def test_every_issue_filed_is_recorded(file: Callable[..., str], scratch: Path) -> None:
    for number in (71, 72):
        file(number, scratchpad_dir=str(scratch))
    assert findings.recorded(scratch) == ["71", "72"]


def test_an_issue_filed_is_to_be_named_in_the_task_in_progress(
    file: Callable[..., str], scratch: Path
) -> None:
    assert file(71, scratchpad_dir=str(scratch)).startswith("#71 is filed. A problem found along")


def test_an_issue_that_cannot_be_recorded_is_told_so(file: Callable[..., str]) -> None:
    assert "names no scratchpad to record it in" in file(71)


@pytest.mark.parametrize(
    ("command", "more"),
    [
        ("gh issue view 71", {}),
        ("gh issue create --title One; gh issue edit 71 --body More", {}),
        (COMMAND, {"agent_id": "a1"}),
    ],
)
def test_nothing_else_is_recorded(
    file: Callable[..., str], scratch: Path, command: str, more: dict[str, str]
) -> None:
    told = file(71, command, scratchpad_dir=str(scratch), **more)
    assert (told, findings.recorded(scratch)) == ("", [])


@pytest.mark.parametrize(
    ("address", "expected"),
    [
        ("git@github.com:deltahdl/deltahdl.git", "deltahdl/deltahdl"),
        ("https://github.com/deltahdl/deltahdl", "deltahdl/deltahdl"),
        ("nowhere", ""),
    ],
)
def test_the_repository_is_the_one_its_remote_names(
    repository: Path, git: Callable[..., str], address: str, expected: str
) -> None:
    git(repository, "remote", "set-url", "origin", address)
    assert findings.own_repository(repository) == expected
