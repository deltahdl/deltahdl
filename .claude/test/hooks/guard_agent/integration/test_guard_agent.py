from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest


@pytest.mark.parametrize(
    ("event", "refused"),
    [
        ({"agent_id": "a1", "tool_name": "Edit"}, False),
        ({"agent_id": "a1", "agent_type": "researcher", "tool_name": "Edit"}, True),
        ({"agent_id": "a1", "tool_name": "Read"}, False),
        (
            {"agent_id": "a1", "tool_name": "Bash", "tool_input": {"command": "git commit -m x"}},
            True,
        ),
        (
            {
                "agent_id": "a1",
                "tool_name": "Bash",
                "tool_input": {"command": "sed -n 1p src/main.cpp > /tmp/x"},
            },
            False,
        ),
        (
            {
                "agent_id": "a1",
                "tool_name": "Bash",
                "tool_input": {"command": "sed -n 1p /tmp/x > src/main.cpp"},
            },
            False,
        ),
        (
            {
                "agent_id": "a1",
                "agent_type": "researcher",
                "tool_name": "Bash",
                "tool_input": {"command": "sed -n 1p /tmp/x > src/main.cpp"},
            },
            True,
        ),
        ({"tool_name": "Agent", "tool_input": {"isolation": "worktree"}}, True),
        ({"tool_name": "Agent"}, False),
        ({"tool_name": "SendMessage", "tool_input": {"to": "a1"}}, False),
        ({"agent_id": "a1", "agent_type": "lrm-reader", "tool_name": "Bash"}, True),
        ({"tool_name": "Edit"}, False),
    ],
)
def test_an_agent_looks_and_edits_and_leaves_git_to_the_session(
    answer: Callable[..., dict[str, Any]],
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    event: dict[str, Any],
    refused: bool,
) -> None:
    monkeypatch.setenv("CLAUDE_PROJECT_DIR", str(tmp_path))
    told = answer("guard_agent.py", {"cwd": str(tmp_path), **event})
    assert (told.get("permissionDecision") == "deny") is refused
