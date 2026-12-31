import sys
from pathlib import Path

import autopilot
import github
import red_runs
import rules

EMPTIED = ("clear", "compact")
FORGOTTEN = (
    "The rules for a change to deltahdl arrive again when its clauses are declared, and those for"
    " issues and commits with the first gh issue command and the first commit. No clause counts as"
    " shown any more, so show each again before citing it, and no clause is declared for a change,"
    " so declare again with lrm.py work before changing src/, test/src/ or lib/cpp/."
)


def last_run(root: Path) -> str | None:
    try:
        return rules.CI_RULES if red_runs.deltahdl_runs(root) else red_runs.sole_job(root)
    except github.Unanswered as error:
        return str(error)


def push_state(path: Path, room: int) -> str:
    text = path.read_text(errors="replace")
    told = f"The per-push state file {path} reads:\n{text}"
    if len(told) <= room:
        return told
    cut = f"\n[Cut: the file holds {len(text)} characters. Read on in it for what is missing here.]"
    return told[: room - len(cut)] + cut


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        if data.get("source") in EMPTIED:
            rules.clear_stamps(data)
        return
    if data.get("hook_event_name") == "PostCompact":
        sys.exit(rules.unfiled("The summary of the compaction", data["compact_summary"]))
    scratch = rules.scratch_dir(data)
    state = autopilot.load(scratch)
    if data.get("source") in EMPTIED:
        rules.clear_stamps(data)
    reminder = [rules.CONTINUE_RULES.format(scratch=scratch)] if state is not None else []
    if data.get("source") != "compact":
        print(*reminder, end="")
        return
    told = last_run(rules.project_dir(data))
    parts = [rules.PRIORITY_RULES, *([told] if told is not None else []), FORGOTTEN]
    if state is not None:
        parts.append(
            f"Autopilot is on ({state['form']}). Its loop, its state and the work left:"
            f" python3 .claude/hooks/autopilot.py show --scratch {scratch}"
        )
    parts += reminder
    if scratch is not None and (scratch / rules.PUSH_STATE).is_file():
        parts.append(push_state(scratch / rules.PUSH_STATE, rules.room_beside(parts)))
    print(rules.fitted(parts), end="")


if __name__ == "__main__":
    main()
