import json
from pathlib import Path
from typing import Any

import pytest

import rules
import run_guard

CLAUDE = Path(rules.__file__).resolve().parents[1]


@pytest.mark.parametrize(
    ("event", "expected"),
    [
        ({"tool_name": "Edit", "tool_input": {"file_path": f"{CLAUDE}/hooks/rules.py"}}, True),
        ({"tool_name": "NotebookEdit", "tool_input": {"notebook_path": f"{CLAUDE}/a.ipynb"}}, True),
        ({"tool_name": "Edit", "tool_input": {"file_path": f"{CLAUDE}/../src/main.cpp"}}, False),
        ({"tool_name": "Edit", "tool_input": {}}, False),
        ({"tool_name": "Edit"}, False),
        ({"tool_name": "Bash", "tool_input": {"file_path": f"{CLAUDE}/hooks/rules.py"}}, False),
        (
            {
                "tool_name": "Edit",
                "agent_id": "a1",
                "tool_input": {"file_path": f"{CLAUDE}/hooks/rules.py"},
            },
            False,
        ),
    ],
)
def test_only_an_edit_of_claudes_own_files_repairs_a_hook(
    event: dict[str, Any], expected: bool
) -> None:
    assert run_guard.repairs_tooling(json.dumps(event)) is expected


def test_an_event_that_is_not_json_repairs_nothing() -> None:
    assert run_guard.repairs_tooling("{") is False
