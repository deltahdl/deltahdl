import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import filing

FINDING = "gh issue create --title A --label hooks"
DECISION = "gh issue create --title A --label 'needs decision'"
OLDER = "a" * 40


@pytest.fixture(name="judge")
def fixture_judge(repository: Path, git: Callable[..., str]) -> Callable[..., None]:
    def record(sha: str | None = None) -> None:
        judged = sha or git(repository, "rev-parse", "origin/main").strip()
        held = {"sha": judged, "failures": [], "gaps": []}
        (repository / ".git/judge_run.json").write_text(json.dumps(held))

    return record


@pytest.fixture(name="change")
def fixture_change(repository: Path, git: Callable[..., str]) -> Callable[[bool], None]:
    def write(committed: bool) -> None:
        (repository / "README.md").write_text("Changed.\n")
        if committed:
            git(repository, "commit", "--quiet", "--all", "--message", "Change it")

    return write


@pytest.fixture(name="reason")
def fixture_reason(
    answer: Callable[..., dict[str, Any]], repository: Path, scratch: Path
) -> Callable[[str], Any]:
    def run(command: str) -> Any:
        event = {
            "cwd": str(repository),
            "scratchpad_dir": str(scratch),
            "tool_input": {"command": command},
        }
        return answer("guard_bash.py", event).get("permissionDecisionReason")

    return run


@pytest.mark.parametrize("committed", [False, True])
def test_a_finding_made_while_the_next_push_is_worked_on_is_not_filed(
    judge: Callable[..., None],
    change: Callable[[bool], None],
    reason: Callable[[str], Any],
    committed: bool,
) -> None:
    judge()
    change(committed)
    assert reason(FINDING) == filing.REFUSAL


def test_a_decision_is_filed_while_the_next_push_is_worked_on(
    judge: Callable[..., None], change: Callable[[bool], None], reason: Callable[[str], Any]
) -> None:
    judge()
    change(False)
    assert reason(DECISION) is None


def test_a_finding_the_run_brings_up_is_filed(
    judge: Callable[..., None], reason: Callable[[str], Any]
) -> None:
    judge()
    assert reason(FINDING) is None


def test_a_finding_made_while_a_push_awaits_its_verdict_is_filed(
    judge: Callable[..., None], change: Callable[[bool], None], reason: Callable[[str], Any]
) -> None:
    judge(OLDER)
    change(False)
    assert reason(FINDING) is None


def test_a_finding_made_before_any_verdict_is_recorded_is_filed(
    change: Callable[[bool], None], reason: Callable[[str], Any]
) -> None:
    change(False)
    assert reason(FINDING) is None
