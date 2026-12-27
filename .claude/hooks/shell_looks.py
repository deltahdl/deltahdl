import itertools
import re
from collections.abc import Callable, Iterable, Iterator, Sequence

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
GIT_LEAVES = {
    "mv": ({"--dry-run", "-n"}, {"--force", "--verbose", "-f", "-k", "-v"}),
    "restore": ({"--staged", "-S"}, {"--quiet", "--source=@", "--source=HEAD", "-q"}),
    "rm": (
        {"--dry-run", "-n"},
        {"--cached", "--force", "--ignore-unmatch", "--quiet", "-f", "-q", "-r"},
    ),
}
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
ASSIGNMENT = re.compile(r"\w+=")
PROGRAMS = re.compile(r"^/(?:usr/|usr/local/|opt/homebrew/)?bin/")


def spelled(word: str) -> set[str]:
    return {word} if word.startswith("--") else {f"-{letter}" for letter in word[1:]}


def git_leaves_files(
    name: str, words: Iterable[str], filled: Callable[[str], str] = str
) -> bool:
    if name not in GIT_LEAVES:
        return False
    ahead = list(itertools.takewhile(lambda word: word != "--", words))
    names = [filled(word) for word in ahead if not word.startswith("-")]
    if any("$" in text or text.startswith(("-", "{")) for text in names):
        return False
    given = {option for word in ahead if word.startswith("-") for option in spelled(word)}
    needed, beside = GIT_LEAVES[name]
    return not needed.isdisjoint(given) and given <= needed | beside


def looks(words: Iterable[Token]) -> bool:
    program, first, *rest = [*itertools.dropwhile(ASSIGNMENT.match, words), "", ""]
    name = PROGRAMS.sub("", program)
    if name == "sed":
        options = [word for word in rest[1:] if word.startswith("-")]
        return first == "-n" and bool(LINES_PRINTED.fullmatch(rest[0])) and not options
    if name == "git":
        shows = first in GIT_LOOKS and not any(word.startswith("--out") for word in rest)
        return shows or git_leaves_files(first, rest)
    return name in LOOKS or (name, first) == ("gh", "issue")


def only_looks(item: Sequence[Token]) -> bool:
    words, targets, _ = shell_reader.split_redirects(item)
    unseen = any(word.nested or FILLS_VARIABLE.search(word) for word in item)
    return not set(targets) - {NOWHERE} and not unseen and looks(words)


def looking_spans(pieces: Iterable[str | list[Token]]) -> Iterator[tuple[int, int]]:
    pipeline: list[Token] = []
    looking = True
    for piece in pieces:
        if not isinstance(piece, str):
            pipeline += itertools.dropwhile(ASSIGNMENT.match, piece)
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
