import re
from collections.abc import Iterable, Iterator, Sequence

import shell_reader
from shell_reader import Token

LOOKS = {
    "cat",
    "cmp",
    "cut",
    "diff",
    "echo",
    "egrep",
    "fgrep",
    "grep",
    "head",
    "ls",
    "nl",
    "rg",
    "stat",
    "tail",
    "tr",
    "wc",
}
GIT_LOOKS = {"blame", "diff", "grep", "log", "ls-files", "show", "status"}
COMPOUNDS = shell_reader.KEYWORDS | {
    "(",
    "alias",
    "case",
    "exec",
    "for",
    "function",
    "select",
}
PIPES = {"|", "|&"}
NOWHERE = "/dev/null"
LINES_PRINTED = re.compile(r"(?:(?:\d+|\$)(?:,(?:\d+|\$))?p;?)+")
FILLS_VARIABLE = re.compile(r"\$\{[^}]*=")
LAST_WORD = re.compile(r"\$\{?_\b")


def prints_lines(words: Sequence[str]) -> bool:
    first, script, *rest = [*words, "", ""]
    return (
        first == "-n"
        and LINES_PRINTED.fullmatch(script) is not None
        and not any(word.startswith("-") for word in rest)
    )


def only_looks(item: Sequence[Token]) -> bool:
    words, targets, _ = shell_reader.split_redirects(item)
    if set(targets) - {NOWHERE} or any(
        word.nested or FILLS_VARIABLE.search(word) for word in item
    ):
        return False
    name, first, *rest = [*words, "", ""]
    if name == "sed":
        return prints_lines(words[1:])
    if name == "git":
        return first in GIT_LOOKS and not any(word.startswith("--out") for word in rest)
    return name in LOOKS or (name, first) == ("gh", "issue")


def looking_spans(pieces: Iterable[str | list[Token]]) -> Iterator[tuple[int, int]]:
    pipeline: list[Token] = []
    looking = True
    for piece in pieces:
        if not isinstance(piece, str):
            pipeline += piece
            looking = looking and only_looks(piece)
        elif piece not in PIPES:
            yield from (token.span for token in pipeline if looking)
            pipeline, looking = [], True


def beside_looks(command: str) -> str:
    try:
        tokens = shell_reader.read(command)
    except ValueError:
        return command
    pieces: list[str | list[Token]] = [*shell_reader.items(tokens), ";"]
    starts = {
        start for piece in pieces for start in ([piece] if isinstance(piece, str) else piece[:1])
    }
    if starts & COMPOUNDS or LAST_WORD.search(command):
        return command
    text = command
    for start, end in looking_spans(pieces):
        text = text[:start] + " " * (end - start) + text[end:]
    return text
