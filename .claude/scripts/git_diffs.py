import re

HUNK = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
NEW = "+++ "


def hunk(line: str) -> tuple[int, int, int, int]:
    found = HUNK.match(line)
    if found is None:
        raise RuntimeError(f"git diff printed {line!r}, a place judge_run.py does not read")
    old, lost, new, gained = found.groups()
    return int(old), int(lost or "1"), int(new), int(gained or "1")


def new_name(line: str) -> str | None:
    name = line.removeprefix(NEW).removesuffix("\t")
    if name.startswith('"'):
        escaped = name[1:-1].encode().decode("unicode_escape")
        name = escaped.encode("latin-1").decode(errors="replace")
    return name[2:] if name.startswith("b/") else None


def added_lines(diff: str) -> tuple[dict[str, set[int]], dict[str, list[str]]]:
    added: dict[str, set[int]] = {}
    text: dict[str, list[str]] = {}
    path = None
    for line in diff.splitlines():
        if line.startswith(NEW):
            path = new_name(line)
            if path:
                added.setdefault(path, set())
                text.setdefault(path, [])
        elif path and line.startswith("@@"):
            _, _, start, count = hunk(line)
            added[path].update(range(start, start + count))
        elif path and line.startswith("+"):
            text[path].append(line[1:])
    return added, text


def moved_path(path: str, listing: str) -> str | None:
    fields = iter(listing.split("\0"))
    for status, old in zip(fields, fields):
        new = next(fields) if status.startswith("R") else path
        if old == path:
            return None if status == "D" else new
    return path


def moved_line(number: int, diff: str) -> int | None:
    shift = 0
    for line in diff.splitlines():
        if not line.startswith("@@"):
            continue
        start, lost, _, gained = hunk(line)
        if number < start + max(lost, 1):
            return None if lost and number >= start else number + shift
        shift += gained - lost
    return number + shift
