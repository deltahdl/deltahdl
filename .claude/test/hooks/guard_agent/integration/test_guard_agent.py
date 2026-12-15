import pytest


@pytest.mark.parametrize(("event", "refused"), [
    ({"agent_id": "a1", "tool_name": "Edit"}, True), ({"agent_id": "a1", "tool_name": "Read"}, False),
    ({"tool_name": "Agent", "tool_input": {"isolation": "worktree"}}, True), ({"tool_name": "Agent"}, False),
    ({"tool_name": "Edit"}, False),
])
def test_agents_are_held_to_reading(answer, event, refused):
    assert (answer("guard_agent.py", event).get("permissionDecision") == "deny") is refused
