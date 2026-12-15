import rules


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    tool = data.get("tool_name")
    tool_input = data.get("tool_input") or {}
    if tool == "Monitor" or (tool == "Bash" and tool_input.get("run_in_background")):
        rules.emit_context("PostToolUse", [rules.BACKGROUND_RULES])


if __name__ == "__main__":
    main()
