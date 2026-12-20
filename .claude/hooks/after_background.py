import rules

WATCHER = "judge_run.py"


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    tool = data.get("tool_name")
    tool_input = data.get("tool_input") or {}
    if tool == "Monitor" or (tool == "Bash" and tool_input.get("run_in_background")):
        watching = WATCHER in str(tool_input.get("command"))
        rules.emit_context(
            "PostToolUse", [rules.CI_RULES if watching else rules.BACKGROUND_RULES]
        )


if __name__ == "__main__":
    main()
