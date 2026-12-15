import rules


def test_a_command_left_running_is_followed_by_the_waiting_rules(answer):
    event = {"tool_name": "Bash", "tool_input": {"run_in_background": True}}
    assert answer("after_background.py", event)["additionalContext"] == rules.BACKGROUND_RULES
