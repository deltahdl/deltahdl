import rules

REASON = (
    "A finished task is deleted, not marked completed: call TaskUpdate again with "
    'status "deleted", so the task list shows only the work that is left. Record what '
    "was done in the push state file and on the issues, not in the task list."
)


def main():
    data = rules.read_input()
    tool_input = data.get("tool_input") or {}
    if tool_input.get("status") == "completed":
        rules.deny([REASON], [])


if __name__ == "__main__":
    main()
