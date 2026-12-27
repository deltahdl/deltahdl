import dataclasses
import fnmatch
import glob
import itertools
import os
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
SOURCES = tuple(scope.rstrip("/").split("/") for scope in citations.CHANGE_SCOPE)


@dataclasses.dataclass(frozen=True)
class Reach:
    whole: bool = False
    folds: bool = False
    sources: Sequence[Sequence[str]] = SOURCES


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


def holds(folder: Path, names: Sequence[str]) -> bool:
    if not folder.is_dir():
        return True
    return any(
        fnmatch.fnmatchcase(each.lower(), name.lower())
        for _, folders, files in os.walk(folder)
        for each in (*folders, *files)
        for name in names
    )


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


def passes_over_case(root: Path) -> bool:
    other = root.with_name(root.name.swapcase())
    return other != root and rules.same_place(other, root)


def stands_for(pattern: str, name: str, folds: bool) -> bool:
    if folds:
        pattern, name = pattern.lower(), name.lower()
    start, cut, _ = pattern.replace("[^", "[!").partition(ANY)
    ends = range(len(name) + 1) if cut else [len(name)]
    return any(fnmatch.fnmatchcase(name[:end], start) for end in ends)


def met(parts: Sequence[str], root: Path, source: Sequence[str], how: Reach) -> str | None:
    folder = [*root.parts, *source]
    for pattern, name in zip(parts, folder):
        if not stands_for(pattern, name, how.folds):
            return None
        if ANY in pattern:
            return "/".join(source)
    below = len(parts) - len(root.parts)
    if below <= 0:
        return "/".join(source) if how.whole else None
    named = itertools.takewhile(lambda part: ANY not in part, parts[len(folder):])
    return "/".join([*source[:below], *named])


def reached(text: str, cwd: Path, root: Path, how: Reach = Reach()) -> set[str]:
    how = dataclasses.replace(how, folds=how.folds or passes_over_case(root))
    found: set[str | None] = set()
    for each in alternatives(text):
        start = known_start(each)
        if start is None:
            return {"/".join(source) for source in how.sources}
        found |= {met(components(start, cwd), root, source, how) for source in how.sources}
    return {name for name in found if name is not None}
