from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import filing


@pytest.mark.parametrize(("label", "expected"), [
    ("hooks", filing.REFUSAL), ("needs decision", None),
])
def test_the_bash_guard_refuses_an_issue_filed_for_a_finding(
    answer: Callable[..., dict[str, Any]], scratch: Path, label: str, expected: str | None
) -> None:
    event = {
        "cwd": str(scratch),
        "scratchpad_dir": str(scratch),
        "tool_input": {"command": f"gh issue create --title A --label '{label}'"},
    }
    assert answer("guard_bash.py", event).get("permissionDecisionReason") == expected
