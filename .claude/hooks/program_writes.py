import dataclasses
import os
import re
from collections.abc import Callable, Iterable, Mapping, Sequence

import commit_files
import source_reach
from commit_files import Syntax
from shell_reader import Token

WRITTEN = "written"
REMOVED = "removed"
COVERED = "covered"
BETWEEN_NAMES = re.compile(r"/(?![^{}]*\})")
HERE = ("", ".", "..")
Given = Mapping[str, Sequence[Token]]


@dataclasses.dataclass(frozen=True)
class Target:
    path: str
    kind: str = WRITTEN
    sources: Sequence[str] = ()
    folds: bool = False

    def whole(self, text: str) -> bool:
        itself = os.path.basename(text.rstrip("/")) in (".", "..")
        return self.kind == COVERED or self.kind == REMOVED and not itself


def landed(folder: str, sources: Iterable[str]) -> list[str]:
    names = [
        BETWEEN_NAMES.split(each)[-1]
        for source in sources
        if source
        for each in source_reach.alternatives(source)
    ]
    return [os.path.join(folder, source_reach.ANY if name in HERE else name) for name in names]


def each(_: Given, names: Iterable[Token]) -> list[Target]:
    return [Target(name) for name in names]


def removed(_: Given, names: Iterable[Token]) -> list[Target]:
    return [Target(name, REMOVED) for name in names]


def copied(given: Given, names: Sequence[Token]) -> list[Target]:
    folders = given.get("target-directory", ())
    if folders:
        return [Target(folders[-1], sources=names)]
    return [Target(names[-1], sources=names[:-1])] if len(names) > 1 else []


def moved(given: Given, names: Sequence[Token]) -> list[Target]:
    gone = names if "target-directory" in given else names[:-1]
    return removed(given, gone) + [
        dataclasses.replace(to, sources=[source.rstrip("/") for source in to.sources])
        for to in copied(given, names)
    ]


PLAIN = Syntax({}, (), ())
COPY = Syntax({"S": "suffix", "t": "target-directory"}, (), ("suffix", "target-directory"))
PROGRAMS: dict[str, tuple[Syntax, Callable[[Given, Sequence[Token]], list[Target]]]] = {
    "cp": (COPY, copied),
    "mv": (COPY, moved),
    "rm": (PLAIN, removed),
    "tee": (PLAIN, each),
    "unlink": (PLAIN, each),
}


def targets(name: str, words: Iterable[Token]) -> list[Target]:
    syntax, find = PROGRAMS[name]
    return find(*commit_files.options(words, syntax))
