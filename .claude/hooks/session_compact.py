from pathlib import Path

import autopilot
import red_runs
import rules

PUSH_STATE = "push_state.md"
PUSH_STATE_LIMIT = 6000


def last_run(root: Path, skipped: frozenset[str]) -> str | None:
    if red_runs.running(root):
        return rules.CI_RULES
    try:
        return red_runs.sole_job(root, skipped)
    except red_runs.Unreadable as error:
        return (
            f"{red_runs.record_path(root)}, where judge_run.py keeps what its last verdict listed,"
            f" cannot be read ({error}), so whether CI passes is unknown: tell the user."
        )


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    scratch = rules.scratch_dir(data)
    state = autopilot.load(scratch)
    reminder = rules.CONTINUE_RULES.format(scratch=scratch) if state is not None else None
    if data.get("source") != "compact":
        if reminder is not None:
            print(reminder)
        return
    rules.clear_stamps(data)
    told = last_run(rules.project_dir(data), autopilot.skipped(state))
    parts = [rules.PRIORITY_RULES, *([told] if told is not None else [])]
    if state is not None:
        parts.append(
            f"Autopilot is on ({state['form']}). {state['loop']} Its state and the work left:"
            f" python3 .claude/hooks/autopilot.py show --scratch {scratch}"
        )
    if scratch is not None and (scratch / PUSH_STATE).is_file():
        text = (scratch / PUSH_STATE).read_text(errors="replace")
        shown = text[:PUSH_STATE_LIMIT]
        if len(text) > PUSH_STATE_LIMIT:
            shown += (
                f"\n[Cut: these are the first {PUSH_STATE_LIMIT} of its {len(text)} characters. "
                f"Read {scratch / PUSH_STATE} whole before acting on it.]"
            )
        parts.append(f"The per-push state file {scratch / PUSH_STATE} reads:\n{shown}")
    parts.append(rules.LRM_RULES)
    parts.append(
        "The rules for commits, pushes, issues and each file arrive again at the commit, push, gh"
        " issue command or first edit of a file they govern; no clause counts as shown any more, so"
        " show each again before citing it, and no clause is declared for a change, so declare"
        " again with lrm.py work before changing src/, test/src/ or lib/cpp/."
    )
    if reminder is not None:
        parts.append(reminder)
    print("\n\n".join(parts))


if __name__ == "__main__":
    main()
