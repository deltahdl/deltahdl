from collections.abc import Callable
from typing import Any

import pytest


@pytest.mark.parametrize(
    ("event", "refused"),
    [
        ({"agent_id": "a1", "tool_name": "Edit"}, True),
        ({"agent_id": "a1", "tool_name": "Read"}, False),
        ({"tool_name": "Agent", "tool_input": {"isolation": "worktree"}}, True),
        ({"tool_name": "Agent"}, False),
        ({"tool_name": "Edit"}, False),
    ],
)
def test_agents_are_held_to_reading(
    answer: Callable[..., dict[str, Any]], event: dict[str, Any], refused: bool
) -> None:
    assert (answer("guard_agent.py", event).get("permissionDecision") == "deny") is refused
