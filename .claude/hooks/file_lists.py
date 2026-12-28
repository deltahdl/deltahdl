import dataclasses
import itertools
import os
from collections.abc import Callable, Iterable, Iterator, Sequence

import git_paths
import shell_steps
from program_writes import COVERED, Target
from shell_reader import Token
from shell_steps import Shell

ITEM = "\1"
PLACE = "{}"
FIND_FLAGS = {"-H", "-L", "-P", "-E", "-X", "-d", "-s", "-x"}
FIND_NAMES = {"-name", "-iname"}
FIND_RUNS = {"-exec", "-execdir", "-ok", "-okdir"}
ENDS = {";", "+"}
XARGS_VALUED = "EIJLPRadns"
GIT_LISTS = {"diff", "diff-index", "diff-tree", "grep", "log", "ls-files", "show", "status"}
SEARCHES = {"fd": 1, "ggrep": 1, "grep": 1, "ls": 0, "rg": 1}
NAMES_PATHS = {"echo", "printf", *SEARCHES}
Destinations = Callable[[Sequence[Token], Shell], Iterable[Target]]


def sought(words: Sequence[str]) -> list[Target]:
    rest = [*itertools.dropwhile(FIND_FLAGS.__contains__, words)]
    paths = [*itertools.takewhile(lambda word: not word.startswith(("-", "(", "!")), rest)]
    tests = ["", *map(str, rest[len(paths):])]
    names = [
        after
        for before, (test, after) in zip(tests, itertools.pairwise(tests[1:]))
        if test in FIND_NAMES and before not in ("!", "-not")
    ]
    return [Target(path, COVERED, only=tuple(names)) for path in paths or ["."]]


def tracked(words: Sequence[Token], shell: Shell) -> list[Target]:
    given, rest = git_paths.parts(words)
    if not rest or rest[0] not in GIT_LISTS:
        return []
    named = [word for word in rest[1:] if not word.startswith("-")] if rest[0] == "ls-files" else []
    if "--" in rest:
        named = rest[rest.index(Token("--")) + 1:]
    return git_paths.covered(shell, given, [rest[0], *(named or [Token(":/")])])


def listed(words: Sequence[Token], shell: Shell, first: bool) -> list[Target]:
    name = os.path.basename(words[0]) if words else ""
    if name == "find":
        return sought(words[1:])
    if name == "git":
        return tracked(words[1:], shell)
    if name == "cat":
        names = map(shell.variables.filled, words[1:])
        return in_lines(text for each in names for text in shell.read(each) or ())
    given: list[str] = [word for word in words[1:] if not word.startswith("-")]
    if first and len(given) <= SEARCHES.get(name, -1):
        given.append(".")
    return [Target(word, COVERED) for word in given] if name in NAMES_PATHS else []


def in_lines(texts: Iterable[str]) -> list[Target]:
    return [Target(line) for text in texts for line in text.split("\n") if line.strip()]


def upstream(shell: Shell) -> list[Target]:
    fed = [text for given in shell.stdin_texts() for text in given or ()]
    return in_lines(fed) + [
        target
        for place, command in enumerate(shell.command.piped)
        for target in listed(command.words, shell, not place)
    ]


def spread(targets: Iterable[Target], files: Sequence[Target]) -> Iterator[Target]:
    for target in targets:
        if target.path == ITEM:
            yield from files
            continue
        path = target.path.replace(ITEM, "$")
        sources = [
            each
            for source in target.sources
            for each in ([file.path for file in files] if ITEM in source else [source])
        ]
        yield dataclasses.replace(target, path=path, sources=sources)


def put(words: Iterable[Token], place: str) -> list[Token]:
    return [Token(word.replace(place, ITEM)) if place in word else word for word in words]


def acted_on(words: Sequence[Token], shell: Shell, find: Destinations) -> Iterator[Target]:
    files = sought(words)
    if "-delete" in words:
        yield from files
    for start, word in enumerate(words, 1):
        if word in FIND_RUNS:
            inner = [*itertools.takewhile(lambda each: each not in ENDS, words[start:])]
            yield from spread(find(put(inner, PLACE), shell), files)


def handed(words: Sequence[Token], shell: Shell, find: Destinations) -> Iterator[Target]:
    files = upstream(shell)
    for start in shell_steps.program_starts(words, XARGS_VALUED):
        options, inner = words[:start], words[start:]
        place = next((after for each, after in itertools.pairwise(options) if each == "-I"), "")
        joined = [word[2:] for word in options if word.startswith("-I") and len(word) > 2]
        named = place or "".join(joined)
        yield from spread(find(put(inner, named) if named else [*inner, Token(ITEM)], shell), files)
