from typing import Any

import pytest

import after_background
import rules


@pytest.mark.parametrize(
    ("event", "told"),
    [
        ({"tool_name": "Bash", "tool_input": {"run_in_background": True}}, True),
        ({"tool_name": "Monitor"}, True),
        ({"tool_name": "Bash", "tool_input": {}}, False),
        ({"tool_name": "Read"}, False),
        ({"tool_name": "Monitor", "agent_id": "a1"}, False),
    ],
)
def test_only_a_command_left_running_is_followed_by_the_waiting_rules(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    event: dict[str, Any],
    told: bool,
) -> None:
    monkeypatch.setattr(rules, "read_input", lambda: event)
    after_background.main()
    assert bool(capsys.readouterr().out) is told
