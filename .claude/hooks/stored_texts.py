import dataclasses
import fnmatch
import itertools
import os
import re
from collections.abc import Collection, Iterable, Iterator, Sequence

import git_paths
import shell_looks
import shell_reader
import shell_steps
from shell_reader import Token
from shell_variables import Variables

Pipeline = list[list[Token]]
HARMLESS = {":", "[", "cd", "chmod", "date", "mkdir", "printf", "pwd", "rm", "rmdir", "sleep"} | {
    "test",
    "true",
}
STORES = {"cat", "echo", "printf"}
REDEFINES = {"alias", "exec", "function", "trap"}
GIT_KEEPS = {"add", "commit", "fetch", "notes", "push", "rev-parse", "tag"}
GH_SENDS = {"api", "issue", "pr", "release", "run"}
HERE = {".", "..", "./", "../"}
OWN_STREAM = {"&", "1", ">"}
VARIABLE = re.compile(r"\$\{[^}]*\}|\$\w+")


@dataclasses.dataclass(frozen=True)
class Ran:
    command: str
    scripts: Collection[str]


def program(item: Iterable[Token]) -> list[Token]:
    words, _, _ = shell_reader.split_redirects(item)
    return [
        *itertools.dropwhile(
            lambda word: word in shell_reader.KEYWORDS or bool(shell_steps.ASSIGNMENT.match(word)),
            words,
        )
    ]


def sends(words: Sequence[Token]) -> bool:
    name = os.path.basename(words[0]) if words else ""
    if name == "git":
        return git_paths.parts(words[1:])[1][:1] in [[Token(each)] for each in GIT_KEEPS]
    return name == "gh" and words[1:2] in [[Token(each)] for each in GH_SENDS]


def shows(item: Sequence[Token]) -> bool:
    words = program(item)
    known = not words or words[0] == "printf" or shell_looks.looks(words)
    return known and only_shows_inside(item)


def only_shows_inside(item: Iterable[Token]) -> bool:
    return not any(shell_looks.FILLS_VARIABLE.search(word) for word in item) and all(
        shows(inner) for word in item for part in word.nested for inner in listed(part)
    )


def harmless(item: Sequence[Token]) -> bool:
    words = program(item)
    known = bool(words) and os.path.basename(words[0]) in HARMLESS
    return shows(item) or (known or sends(words)) and only_shows_inside(item)


def listed(tokens: Iterable[Token]) -> list[list[Token]]:
    return [item for item in shell_reader.items(tokens) if isinstance(item, list)]


def pipelines(tokens: Iterable[Token]) -> Iterator[Pipeline]:
    current: Pipeline = []
    for item in shell_reader.items(tokens):
        if isinstance(item, list):
            current.append(item)
        elif item not in shell_looks.PIPES:
            yield current
            current = []
    yield current


def file_filled(item: Sequence[Token], command: str) -> Token | None:
    streams = [
        word
        for operator, word in itertools.pairwise(item)
        if operator in shell_reader.REDIRECTS and isinstance(operator, shell_reader.Operator)
        and command[operator.span[0]] in OWN_STREAM
    ]
    return streams[-1] if streams else None


def every_word(item: Iterable[Token]) -> Iterator[str]:
    for word in item:
        yield word
        yield word.body or ""
        for inner in word.nested:
            yield from every_word(inner)


def may_name(text: str, name: str, variables: Variables) -> bool:
    given = variables.filled(text)
    last = os.path.basename(name)
    if last in given or given in HERE or name.startswith(given.rstrip("/") + "/"):
        return bool(given)
    pattern = VARIABLE.sub("*", os.path.basename(given.rstrip("/")))
    return fnmatch.fnmatchcase(last, pattern)


def stored(pipeline: Pipeline, others: Iterable[Pipeline], ran: Ran, known: Variables) -> bool:
    words, command = program(pipeline[-1]), ran.command
    target = file_filled(pipeline[-1], command)
    if target is None or not words or os.path.basename(words[0]) not in STORES or "-v" in words:
        return False
    name = known.filled(target)
    if "$" in name or any(os.path.basename(name) in script for script in ran.scripts):
        return False
    return not any(
        may_name(word, name, known)
        for other in others
        if not all(map(harmless, other)) or any(file_filled(item, command) for item in other)
        for item in other
        for word in every_word(item)
    )


def defines(tokens: Sequence[Token]) -> bool:
    return any(
        (opened, closed) == ("(", ")") and not isinstance(name, shell_reader.Operator)
        for name, opened, closed in zip(tokens, tokens[1:], tokens[2:])
    )


def spans(tokens: Iterable[Token]) -> Iterator[tuple[int, int]]:
    for token in tokens:
        yield token.span
        yield token.body_span


def beside_stored(command: str, scripts: Collection[str] = ()) -> str:
    text = shell_looks.beside_looks(command)
    tokens, broken = shell_reader.attempt(command)
    parts = [*pipelines(tokens)]
    starts = {word for part in parts for item in part for word in item[:1]}
    if broken or starts & REDEFINES or defines(tokens):
        return text
    known, ran = Variables(tokens), Ran(command, scripts)
    for place, part in enumerate(parts):
        others = parts[:place] + parts[place + 1:]
        if all(map(harmless, part)) and (
            sends(program(part[-1])) or stored(part, others, ran, known)
        ):
            for start, end in spans(token for item in part for token in item):
                text = text[:start] + " " * (end - start) + text[end:]
    return text
