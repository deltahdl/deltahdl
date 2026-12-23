from pathlib import Path

import autopilot
import citations
import red_runs
import rules


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    tool_input = data.get("tool_input") or {}
    path = tool_input.get("file_path") or tool_input.get("notebook_path") or ""
    root = rules.project_dir(data).resolve()
    try:
        relative = Path(path).resolve().relative_to(root).as_posix()
    except ValueError:
        return
    problems = new_citation_problems(data, relative, Path(path), tool_input)
    if relative.startswith(citations.CHANGE_SCOPE):
        problems = citations.change_problems(data, f"This edit of {relative}") + problems
        problems += red_runs.batch_problems(root, autopilot.skipped_in(data))
    if relative.startswith("test/src/"):
        block = rules.TEST_RULES
    elif relative.startswith("src/"):
        block = rules.SRC_RULES
    else:
        block = None
    blocks = (
        [block, rules.LRM_RULES] if block and rules.first_time(data, "file-" + relative) else []
    )
    if problems:
        rules.deny(problems, blocks)
    elif blocks:
        rules.emit_context("PreToolUse", blocks)


def new_citation_problems(
    data: rules.Event, relative: str, full: Path, tool_input: rules.Event
) -> list[str]:
    if not relative.startswith(citations.CHANGE_SCOPE) or not relative.endswith((".cpp", ".h")):
        return []
    if "content" in tool_input:
        before = full.read_text(errors="replace") if full.is_file() else ""
        after = tool_input.get("content") or ""
    else:
        before = tool_input.get("old_string") or ""
        after = tool_input.get("new_string") or ""
    fresh = set(citations.SUBCLAUSE_ARG.findall(after)) - set(
        citations.SUBCLAUSE_ARG.findall(before)
    )
    return citations.unread_problems(
        data, f"{relative} (a new Subclause citation)", citations.subclause_ids(fresh)
    )


if __name__ == "__main__":
    main()
