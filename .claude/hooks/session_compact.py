import autopilot
import rules

PUSH_STATE = "push_state.md"
PUSH_STATE_LIMIT = 6000


def main():
    data = rules.read_input()
    scratch = rules.scratch_dir(data)
    reminder = rules.CONTINUE_RULES.format(scratch=scratch if scratch is not None else "<scratchpad>")
    if data.get("source") != "compact":
        print(reminder)
        return
    rules.clear_stamps(data)
    parts = []
    state = autopilot.load(scratch)
    if state is not None:
        parts.append(
            f"Autopilot is on ({state['form']}). {state['loop']} "
            f"Its state and the work left: python3 .claude/hooks/autopilot.py show --scratch {scratch}"
        )
    if scratch is not None and (scratch / PUSH_STATE).is_file():
        text = (scratch / PUSH_STATE).read_text(errors="replace")
        parts.append(f"The per-push state file {scratch / PUSH_STATE} reads:\n{text[:PUSH_STATE_LIMIT]}")
    parts.append(rules.LRM_RULES)
    parts.append(
        "The rules for commits, pushes, issues and each file arrive again at the commit, push, gh issue command "
        "or first edit of a file they govern; no clause counts as shown any more, so show each again before citing it, "
        "and no clause is declared for a change, so declare again with lrm.py work before changing src/, test/ or lib/."
    )
    parts.append(reminder)
    print("\n\n".join(parts))


if __name__ == "__main__":
    main()
