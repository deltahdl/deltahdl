from pathlib import Path

import rules


def main():
    data = rules.read_input()
    tool_input = data.get("tool_input") or {}
    path = tool_input.get("file_path") or tool_input.get("notebook_path") or ""
    root = rules.project_dir(data).resolve()
    try:
        relative = Path(path).resolve().relative_to(root).as_posix()
    except ValueError:
        return
    if relative.startswith("test/"):
        block = rules.TEST_RULES
    elif relative.startswith("src/"):
        block = rules.SRC_RULES
    else:
        return
    if rules.first_time(data, "file-" + relative):
        rules.emit_context("PreToolUse", [block])


if __name__ == "__main__":
    main()
