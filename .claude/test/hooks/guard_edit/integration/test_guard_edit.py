from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import rules

MAIN = "src/main.cpp"
UNIT = "test/src/unit/test_main.cpp"
pytestmark = pytest.mark.usefixtures("clauses")


@pytest.fixture(name="edit")
def fixture_edit(
    answer: Callable[..., dict[str, Any]], repository: Path, scratch: Path
) -> Callable[..., dict[str, Any]]:
    def run(name: str, agent_id: str = "", **tool_input: Any) -> dict[str, Any]:
        event = {
            "tool_name": "Edit",
            "cwd": str(repository),
            "scratchpad_dir": str(scratch),
            "agent_id": agent_id,
            "tool_input": {"file_path": str(repository / name), **tool_input},
        }
        return answer("guard_edit.py", event)

    return run


@pytest.mark.parametrize(("name", "shown"), [(MAIN, rules.SRC_RULES), (UNIT, rules.TEST_RULES)])
def test_an_edit_with_a_clause_declared_is_shown_the_files_rules(
    edit: Callable[..., dict[str, Any]],
    declare: Callable[..., dict[str, Any]],
    name: str,
    shown: str,
) -> None:
    declare("6.18")
    assert edit(name, old_string="a", new_string="b") == {
        "hookEventName": "PreToolUse",
        "additionalContext": f"{shown}\n\n{rules.LRM_RULES}",
    }


def test_the_files_rules_are_shown_once(
    edit: Callable[..., dict[str, Any]], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18")
    edit(MAIN)
    assert edit(MAIN) == {}


@pytest.mark.parametrize("name", [MAIN, UNIT, "lib/cpp/a.h"])
def test_an_edit_with_no_clause_declared_is_refused(
    edit: Callable[..., dict[str, Any]], name: str
) -> None:
    assert (
        f"This edit of {name} changes deltahdl, and no clause is declared" in edit(name)[
            "permissionDecisionReason"
        ]
    )


@pytest.mark.parametrize(("state", "refused"), [("OPEN", True), ("CLOSED", False)])
def test_an_edit_waits_until_every_issue_is_settled(
    edit: Callable[..., dict[str, Any]],
    declare: Callable[..., dict[str, Any]],
    owing: Callable[[str], str],
    state: str,
    refused: bool,
) -> None:
    declare("6.18")
    owing(state)
    assert ("The 1 left: #5 (" in edit(MAIN).get("permissionDecisionReason", "")) is refused


@pytest.mark.usefixtures("ci_runs")
def test_an_edit_goes_through_while_a_run_is_watched(
    edit: Callable[..., dict[str, Any]],
    declare: Callable[..., dict[str, Any]],
    owing: Callable[[str], str],
) -> None:
    declare("6.18")
    owing("OPEN")
    assert "permissionDecision" not in edit(MAIN)


@pytest.mark.parametrize("name", ["README.md", "scripts/tool.py", "../elsewhere.cpp"])
def test_an_edit_of_any_other_file_gets_no_answer(
    edit: Callable[..., dict[str, Any]], name: str
) -> None:
    assert edit(name, new_string='Subclause("26.3")') == {}


def test_an_agents_edit_is_left_to_the_agent_hook(edit: Callable[..., dict[str, Any]]) -> None:
    assert edit(MAIN, agent_id="a1") == {}


@pytest.mark.parametrize(("name", "tool_input", "refused"), [
    (MAIN, {"old_string": "", "new_string": 'Subclause("26.3")'}, True),
    (MAIN, {"old_string": 'Subclause("26.3")', "new_string": 'x Subclause("26.3")'}, False),
    (MAIN, {"content": 'Subclause("26.3")'}, True),
    ("src/new.cpp", {"content": 'Subclause("26.3")'}, True),
    ("src/new.cpp", {"content": None}, False),
    ("src/notes.txt", {"content": 'Subclause("26.3")'}, False),
])
def test_a_new_citation_of_an_unread_clause_is_refused(
    edit: Callable[..., dict[str, Any]],
    declare: Callable[..., dict[str, Any]],
    name: str,
    tool_input: dict[str, Any],
    refused: bool,
) -> None:
    declare("6.18")
    assert (
        "cites §26.3, which has not been shown" in edit(name, **tool_input).get(
            "permissionDecisionReason", ""
        )
    ) is refused
