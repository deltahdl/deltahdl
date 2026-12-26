import dataclasses
import itertools
import re
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from pathlib import Path

import citations
import rules
import shell_reader
from shell_reader import Token

GIT_VALUED = {
    "-C",
    "-c",
    "--attr-source",
    "--config-env",
    "--git-dir",
    "--namespace",
    "--work-tree",
}
FLAGS = ("all", "edit", "interactive", "patch", "update")
JOINED = {"gpg-sign", "untracked-files"}
EVERYTHING = {"all", "update"}
NAMES_END = {"--", "--end-of-options"}
UNREADABLE = re.compile(r"\$|^-|\{[^{}]*(?:,|\.\.)[^{}]*\}")
PATTERN = re.compile(r"^:|[*?\[]")
HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", re.M)
STAGE_FIRST = (
    "so it cannot judge what the commit holds: stage its files in a call of their own first, then"
    " commit what is staged."
)


@dataclasses.dataclass(frozen=True)
class Syntax:
    letters: Mapping[str, str]
    valued: Sequence[str]
    picks: frozenset[str]
    untracked: str


ADD = Syntax(
    {"A": "all", "U": "unified", "e": "edit", "i": "interactive", "p": "patch", "u": "update"},
    ("chmod", "inter-hunk-context", "pathspec-from-file", "unified"),
    frozenset({"edit", "interactive", "patch"}),
    "all",
)
COMMIT = Syntax(
    {
        "C": "reuse-message",
        "F": "file",
        "S": "gpg-sign",
        "U": "unified",
        "a": "all",
        "c": "reedit-message",
        "m": "message",
        "p": "patch",
        "t": "template",
        "u": "untracked-files",
    },
    (
        "author",
        "cleanup",
        "date",
        "file",
        "fixup",
        "inter-hunk-context",
        "message",
        "pathspec-from-file",
        "reedit-message",
        "reuse-message",
        "squash",
        "template",
        "trailer",
        "unified",
    ),
    frozenset({"interactive", "patch"}),
    "no",
)
SYNTAX = {"add": ADD, "commit": COMMIT, "stage": ADD}


@dataclasses.dataclass(frozen=True)
class GitCall:
    name: str
    words: Sequence[Token]
    folders: frozenset[Path | None]
    inputs: Sequence[tuple[Token, Token]]
    filled: Callable[[str], str]
    text: str
    runner: str

    def may_be(self, name: str) -> bool:
        return self.name == name or "$" in self.name


class Unread(ValueError):
    def __init__(self, unknown: str) -> None:
        super().__init__(f"The hook cannot tell {unknown}, {STAGE_FIRST}")


def git_parts[Text: str](words: Iterable[Text]) -> tuple[list[Text], list[Text]]:
    folders: list[Text] = []
    rest = list(words)
    while rest and rest[0].startswith("-"):
        option = rest.pop(0)
        values = [rest.pop(0)] if option in GIT_VALUED and rest else []
        folders += values if option == "-C" else []
    return folders, rest


def tail(word: Token, start: int) -> Token:
    rest = Token(word[start:])
    rest.nested, rest.span = word.nested, word.span
    return rest


def letter_options(
    word: Token, syntax: Syntax, after: Iterator[Token]
) -> Iterator[tuple[str, Token]]:
    for end, letter in enumerate(word[1:], 2):
        option = syntax.letters.get(letter, letter)
        if option in syntax.valued:
            yield option, tail(word, end) or next(after, Token())
            return
        yield option, Token()
        if option in JOINED:
            return


def long_option(word: Token, syntax: Syntax, after: Iterator[Token]) -> tuple[str, Token]:
    asked, equals, _ = word[2:].partition("=")
    known = (*FLAGS, *syntax.valued)
    option = next((name for name in known if name.startswith(asked)), asked)
    if option in syntax.valued and not equals:
        return option, next(after, Token())
    return option, tail(word, len(f"--{asked}{equals}"))


def options(
    words: Iterable[Token], syntax: Syntax
) -> tuple[dict[str, list[Token]], list[Token]]:
    given: dict[str, list[Token]] = {}
    names: list[Token] = []
    stream = iter(words)
    for word in stream:
        if word in NAMES_END:
            names += stream
        elif word.startswith("--"):
            option, value = long_option(word, syntax, stream)
            given.setdefault(option, []).append(value)
        elif word.startswith("-") and word != "-":
            for option, value in letter_options(word, syntax, stream):
                given.setdefault(option, []).append(value)
        else:
            names.append(word)
    return given, names


def message(call: GitCall, root: Path) -> str | None:
    given, _ = options(call.words, COMMIT)
    if "message" in given:
        return "\n\n".join(
            call.text[slice(*said.span)] if said.nested else said for said in given["message"]
        )
    if "file" not in given:
        return None
    source = given["file"][-1]
    if source == "-":
        bodies = (word.body for operator, word in call.inputs if operator in shell_reader.HEREDOCS)
        return next(bodies, None)
    paths = [(folder or root) / Path(source).expanduser() for folder in call.folders]
    return next((path.read_text(errors="replace") for path in paths if path.is_file()), None)


def status_paths(folder: Path, name: str, untracked: str = "all") -> set[str]:
    asked = ("--porcelain", "-z", "--no-renames", f"--untracked-files={untracked}")
    listing = rules.git(folder, "status", *asked, "--", name)
    return {entry[3:] for entry in listing.split("\0") if entry}


def named(
    call: GitCall, name: str, folder: Path | None, root: Path, written: Iterable[str]
) -> set[str]:
    base, path = folder or root, Path(name).expanduser()
    untracked = SYNTAX[call.name].untracked
    if folder is None and not path.is_absolute():
        raise Unread(f"which folder git {call.name} runs in, and so which file {name} is")
    if PATTERN.search(name):
        known = status_paths(base, name, untracked) if base.is_dir() else set[str]()
        return known.union(written)
    place = base / path
    place = place.resolve() if place.is_dir() else place.parent.resolve() / place.name
    if not place.is_relative_to(root):
        return set()
    if place.is_dir():
        inside = {each for each in written if (root / each).is_relative_to(place)}
        return status_paths(place, ".", untracked) | inside
    return {place.relative_to(root).as_posix()}


def taken_by(call: GitCall, root: Path, written: Iterable[str]) -> set[str]:
    folders = [
        folder
        for folder in call.folders
        if folder is None or folder.resolve().is_relative_to(root)
    ]
    if not folders:
        return set()
    if call.runner:
        raise Unread(f"which files {call.runner} names in git {call.name}")
    if call.name not in SYNTAX:
        raise Unread(f"what git {call.name} does")
    syntax = SYNTAX[call.name]
    given, words = options(call.words, syntax)
    if "pathspec-from-file" in given:
        raise Unread(f"which files git {call.name} --pathspec-from-file names")
    names = [call.filled(word) for word in words]
    unread = next(filter(UNREADABLE.search, names), None)
    if unread is not None:
        raise Unread(f"which files {unread} names in git {call.name}")
    found: set[str] = set()
    if EVERYTHING & given.keys() or not names and syntax.picks & given.keys():
        found = status_paths(root, ".", syntax.untracked).union(written)
    for name, folder in itertools.product(names, folders):
        found |= named(call, name, folder, root, written)
    return found


def taken_in(calls: Iterable[GitCall], root: Path, written: Iterable[str]) -> set[str]:
    real, changed = root.resolve(), set(written)
    asked = [call for call in calls if call.name in SYNTAX or call.may_be("commit")]
    return {path for call in asked for path in taken_by(call, real, changed)}


def parse_added(diff: str) -> set[int]:
    added: set[int] = set()
    for found in HUNK.finditer(diff):
        start = int(found.group(1))
        count = int(found.group(2) or "1")
        added.update(range(start, start + count))
    return added


def worktree_entry(root: Path, path: str) -> citations.Entry:
    full = root / path
    content = full.read_text(errors="replace") if full.is_file() else None
    known = rules.git_says(root, "ls-files", "--error-unmatch", "--", path)
    if content is not None and not known:
        diff = "".join("+" + line + "\n" for line in content.splitlines())
        return (path, content, set(range(1, content.count("\n") + 2)), diff)
    diff = rules.git(root, "diff", "-U0", "HEAD", "--", path)
    return (path, content, parse_added(diff), diff)


def entries(root: Path, taken: set[str]) -> list[citations.Entry]:
    asked = ("--name-status", "-z", "--no-renames", "--diff-filter=u")
    listing = rules.git(root, "diff", "--cached", *asked).split("\0")
    states = {path: state for state, path in itertools.batched(listing[:-1], 2)}
    found: list[citations.Entry] = []
    for path in sorted(states.keys() | taken):
        if path in taken:
            found.append(worktree_entry(root, path))
            continue
        content = None if states[path] == "D" else rules.git(root, "show", f":{path}")
        diff = rules.git(root, "diff", "-U0", "--cached", "--", path)
        found.append((path, content, parse_added(diff), diff))
    return found
