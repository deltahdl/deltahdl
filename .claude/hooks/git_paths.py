import dataclasses
import glob
import itertools
import os
import re
from collections.abc import Iterable, Mapping, Sequence
from pathlib import Path

import commit_files
import program_writes
import shell_steps
import source_reach
from program_writes import Target
from shell_reader import Token
from shell_steps import Shell

VALUED = {
    "-C",
    "-c",
    "--attr-source",
    "--config-env",
    "--git-dir",
    "--namespace",
    "--work-tree",
}
WORK_TREE = ("--work-tree", "GIT_WORK_TREE")
GIT_DIR = ("--git-dir", "GIT_DIR")
ANY_CASE = ("--icase-pathspecs", "GIT_ICASE_PATHSPECS")
SIGNS = {"/": "top", "!": "exclude", "^": "exclude"}
WILD = re.compile(r"[*?[]")
WILD_FOLDERS = re.compile(r"\*\*")
Given = Mapping[str, Sequence[Token]]


@dataclasses.dataclass(frozen=True)
class Place:
    start: Path | None
    names: Path | None
    top: Path | None
    kept: Path | None

    def folders(self) -> set[Path | None]:
        return {self.start, self.names, self.kept}


@dataclasses.dataclass(frozen=True)
class Spec:
    path: str
    magic: frozenset[str] = frozenset()

    def patterns(self) -> list[str]:
        if "literal" in self.magic:
            return [glob.escape(self.path)]
        wild = WILD_FOLDERS if "glob" in self.magic else WILD
        found = [(each, wild.search(each)) for each in source_reach.alternatives(self.path)]
        return [each[:at.start()] + source_reach.ANY if at else each for each, at in found]


def parts(words: Iterable[Token]) -> tuple[dict[str, list[Token]], list[Token]]:
    given: dict[str, list[Token]] = {}
    rest = list(words)
    while rest and rest[0].startswith("-"):
        word = rest.pop(0)
        name, equals, _ = word.partition("=")
        value = commit_files.tail(word, len(name + equals))
        given.setdefault(name, []).append(rest.pop(0) if word in VALUED and rest else value)
    return given, rest


def setting(shell: Shell, given: Given, names: tuple[str, str]) -> str | None:
    option, variable = names
    if option in given:
        return shell.variables.filled(given[option][-1]) or None
    known = variable in shell.variables.given
    return shell.variables.filled(f"${{{variable}}}") or None if known else None


def led(start: Path | None, text: str) -> Path | None:
    return shell_steps.moved(start, shell_steps.folder_named(text, True))


def top_of(start: Path | None, root: Path) -> Path | None:
    if start is None:
        return None
    around = (start, *start.parents)
    return next((each for each in around if each == root or (each / ".git").exists()), start)


def places(shell: Shell, given: Given) -> list[Place]:
    tree, kept = (setting(shell, given, names) for names in (WORK_TREE, GIT_DIR))
    found = []
    for start in shell.command.cwds:
        for word in given.get("-C", ()):
            start = led(start, shell.variables.filled(word))
        store = None if kept is None else led(start, kept)
        held = start if kept is None else store and store.parent
        if tree is None:
            top = top_of(start, shell.root) if kept is None else start
            found.append(Place(start, start, top, held))
        else:
            top = led(start, tree)
            inside = start is not None and top is not None and start.is_relative_to(top)
            found.append(Place(start, start if inside else top, top, held))
    return found


def spelled(path: Path | None, text: str) -> str:
    return text if path is None else glob.escape(str(path))


def bases(shell: Shell, given: Given) -> tuple[list[str], list[str]]:
    folder = os.path.join("", *given.get("-C", ()))
    tree = os.path.join(folder, setting(shell, given, WORK_TREE) or "")
    at = places(shell, given)
    names = {folder if each.names == each.start else spelled(each.names, tree) for each in at}
    return sorted(names), sorted({spelled(each.top, tree or ".") for each in at})


def spec(text: str) -> Spec:
    if not text.startswith(":"):
        return Spec(text)
    if text.startswith(":("):
        inside, _, path = text[2:].partition(")")
        magic = {word.partition(":")[0] for word in inside.split(",")}
    else:
        rest = text[1:].lstrip("".join(SIGNS))
        magic = {SIGNS[sign] for sign in text[1:len(text) - len(rest)]}
        path = rest.removeprefix(":")
    return Spec(path or ".", frozenset(magic))


def only_leaves_out(name: str, after: Sequence[Token], shell: Shell) -> bool:
    names = commit_files.options(after, commit_files.MOVE)[1]
    if name == "checkout":
        names = [*after[after.index("--") + 1:]] if "--" in after else names[1:] or names
    asked = [spec(shell.variables.filled(word)) for word in names]
    return bool(asked) and all("exclude" in each.magic for each in asked)


def covered(shell: Shell, given: Given, rest: Sequence[Token]) -> list[Target]:
    names, tops = bases(shell, given)
    folds = setting(shell, given, ANY_CASE) is not None or ANY_CASE[0] in given
    found = [
        Target(path, program_writes.COVERED)
        for path in tops
        if only_leaves_out(rest[0], rest[1:], shell)
    ]
    for word in rest[1:]:
        text = shell.variables.filled(word)
        each = spec(text if text.startswith(":") else word)
        if word.startswith("-") or "exclude" in each.magic:
            continue
        around = tops if "top" in each.magic else names
        found += [
            Target(
                os.path.join(base, pattern),
                program_writes.COVERED,
                folds=folds or "icase" in each.magic,
            )
            for base, pattern in itertools.product(around, each.patterns())
        ]
    return found
