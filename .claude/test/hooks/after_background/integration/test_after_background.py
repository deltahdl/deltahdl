from collections.abc import Callable
from typing import Any

import pytest

import rules


@pytest.mark.parametrize(
    ("command", "told"),
    [
        ("python3 -m pytest", rules.BACKGROUND_RULES),
        ('python3 .claude/scripts/judge_run.py "$(git rev-parse HEAD)"', rules.CI_RULES),
    ],
)
def test_a_command_left_running_is_followed_by_the_rules_for_its_wait(
    answer: Callable[..., dict[str, Any]], command: str, told: str
) -> None:
    event = {"tool_name": "Bash", "tool_input": {"command": command, "run_in_background": True}}
    assert answer("after_background.py", event)["additionalContext"] == told
