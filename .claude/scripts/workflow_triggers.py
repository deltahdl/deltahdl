import re
from collections.abc import Iterable

UNREAD_GLOB = re.compile(r"[?+\[\]!]|\s#")
Entry = tuple[str, list[str]]
Filters = tuple[list[str], list[str]]


def indent(line: str) -> int:
    return len(line) - len(line.lstrip())


def mapping(lines: Iterable[str]) -> dict[str, Entry]:
    lines = [
        line
        for line in lines
        if line.strip() and not line.lstrip().startswith("#") and line.strip() != "---"
    ]
    depth = min((indent(line) for line in lines), default=0)
    found: dict[str, Entry] = {}
    key = ""
    for line in lines:
        if indent(line) > depth:
            found[key][1].append(line)
            continue
        name, colon, value = line.strip().partition(":")
        if not colon:
            raise RuntimeError(
                f"the line {line.strip()!r} is not a key, which judge_run.py does not read"
            )
        key = name.strip().strip("'\"")
        found[key] = (value.strip(), [])
    return found


def patterns(entry: Entry, what: str) -> list[str]:
    value, nested = entry
    if value:
        raise RuntimeError(
            f"its push {what} are written inline ({value}), which judge_run.py does not read"
        )
    found = []
    for line in nested:
        text = line.strip()
        if not text.startswith("- "):
            raise RuntimeError(f"its push {what} hold {text!r}, which is not a list item")
        found.append(text[2:].strip().strip("'\""))
    unread = [pattern for pattern in found if UNREAD_GLOB.search(pattern)]
    if unread:
        raise RuntimeError(
            f"its push {what} hold {', '.join(unread)}, a form judge_run.py does not read"
        )
    return found


def push_filter(text: str, path: str) -> tuple[str, Filters | None]:
    top = mapping(text.splitlines())
    if "on" not in top or top["on"][0]:
        raise RuntimeError("it has no on: block of events, the only form judge_run.py reads")
    title = top["name"][0].strip("'\"") if "name" in top else path
    events = mapping(top["on"][1])
    if "push" not in events:
        return title, None
    if events["push"][0]:
        raise RuntimeError(
            f"its push trigger is written inline ({events['push'][0]}), which judge_run.py does not"
            " read"
        )
    filters = mapping(events["push"][1])
    unread = sorted(set(filters) - {"branches", "paths"})
    if unread:
        raise RuntimeError(
            f"its push trigger has {', '.join(unread)}, which judge_run.py does not read"
        )
    branches = patterns(filters["branches"], "branches") if "branches" in filters else ["**"]
    paths = patterns(filters["paths"], "paths") if "paths" in filters else ["**"]
    return title, (branches, paths)


def glob_regex(pattern: str) -> re.Pattern[str]:
    parts = re.split(r"(\*\*/|\*\*|\*)", pattern)
    table = {"**/": "(?:.*/)?", "**": ".*", "*": "[^/]*"}
    return re.compile("".join(table.get(part, re.escape(part)) for part in parts) + r"\Z")


def watched(push: Filters | None, branch: str, files: Iterable[str]) -> list[str]:
    if push is None:
        return []
    branches, paths = ([glob_regex(pattern) for pattern in patterns_of] for patterns_of in push)
    if not any(pattern.match(branch) for pattern in branches):
        return []
    return [file for file in files if any(pattern.match(file) for pattern in paths)]
