import fnmatch
import glob
import itertools
import re
from collections.abc import Sequence
from pathlib import Path

import citations
import rules

ANY = "\0"
UNKNOWN = "$"
BRACES = re.compile(r"(?<!\$)\{([^{}]*(?:,|\.\.)[^{}]*)\}")
MOST_BRACES = 6
NUMBERS = "[-0-9]*"
LETTER = "?"
SOURCES = [scope.rstrip("/").split("/") for scope in citations.CHANGE_SCOPE]


def listed(inside: str) -> list[str]:
    if "," in inside:
        return inside.split(",")
    return [LETTER if inside[:1].isalpha() else NUMBERS]


def alternatives(text: str) -> list[str]:
    found = BRACES.search(text)
    if found is None:
        return [text]
    if text.count("{") > MOST_BRACES:
        return [text[:text.index("{")] + ANY]
    before, after = text[:found.start()], text[found.end():]
    return [each for part in listed(found[1]) for each in alternatives(before + part + after)]


def known_start(text: str) -> str | None:
    known, unknown, rest = text.partition(UNKNOWN)
    if not unknown:
        return text
    return known + ANY if known and ".." not in rest.split("/") else None


def components(text: str, cwd: Path) -> list[str]:
    path = rules.from_home(text)
    parts = [] if path.is_absolute() else [glob.escape(part) for part in cwd.parts]
    for part in path.parts:
        if part == "..":
            parts = parts[:1] + parts[1:-1]
        else:
            parts.append(part)
    return parts


def stands_for(pattern: str, name: str) -> bool:
    start, cut, _ = pattern.replace("[^", "[!").partition(ANY)
    ends = range(len(name) + 1) if cut else [len(name)]
    return any(fnmatch.fnmatchcase(name[:end], start) for end in ends)


def met(parts: Sequence[str], root: Path, source: Sequence[str], whole: bool) -> str | None:
    folder = [*root.parts, *source]
    for pattern, name in zip(parts, folder):
        if not stands_for(pattern, name):
            return None
        if ANY in pattern:
            return "/".join(source)
    below = len(parts) - len(root.parts)
    if below <= 0:
        return "/".join(source) if whole else None
    named = itertools.takewhile(lambda part: ANY not in part, parts[len(folder):])
    return "/".join([*source[:below], *named])


def reached(
    text: str,
    cwd: Path,
    root: Path,
    whole: bool = False,
    sources: Sequence[Sequence[str]] = SOURCES,
) -> set[str]:
    found: set[str | None] = set()
    for each in alternatives(text):
        start = known_start(each)
        if start is None:
            return {"/".join(source) for source in sources}
        found |= {met(components(start, cwd), root, source, whole) for source in sources}
    return {name for name in found if name is not None}
