import dataclasses
import itertools
import os
import re
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from pathlib import Path

import citations
import rules
import shell_looks
import shell_reader
from shell_reader import Token

JOINED = {"gpg-sign", "in-place", "module", "rebase", "untracked-files"}
EVERYTHING = {"all", "update"}
NAMES_END = {"--", "--end-of-options"}
UNREADABLE = re.compile(r"\$|^-|\{[^{}]*(?:,|\.\.)[^{}]*\}")
PATTERN = re.compile(r"^:|[*?\[]")
HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", re.M)
UNREAD_PATCH = "the files of a patch the hook cannot read"
UNRESOLVED = " (from a folder the hook cannot resolve)"
UNNAMED = " (a path the hook cannot resolve)"
UNSURE = (UNRESOLVED, UNNAMED)
TRAILER = re.compile(r"([A-Za-z0-9-]+)[ \t]*[=:]")
TESTS = {"[", "[[", "test"}
KNOWN = ("rev-parse", "--verify", "--quiet")
STAGE_FIRST = (
    "so it cannot judge what the commit holds: stage its files in a call of their own first, then"
    " commit what is staged."
)
Side = tuple[str, Sequence[str] | None]


@dataclasses.dataclass(frozen=True)
class Syntax:
    letters: Mapping[str, str]
    flags: Sequence[str]
    valued: Sequence[str]
    picks: frozenset[str] = frozenset()
    untracked: str = "no"


ADD = Syntax(
    {"A": "all", "U": "unified", "e": "edit", "i": "interactive", "p": "patch", "u": "update"},
    ("all", "edit", "interactive", "patch", "update"),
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
    ("all", "amend", "interactive", "patch"),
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
APPLY = Syntax(
    {"3": "3way", "C": "context", "p": "strip"}, ("3way", "cached", "index"), ("context", "strip")
)
MOVE = Syntax(
    {
        "B": "branch",
        "C": "branch",
        "S": "staged",
        "U": "unified",
        "b": "branch",
        "c": "branch",
        "s": "source",
    },
    ("staged",),
    (
        "branch",
        "conflict",
        "create",
        "force-create",
        "inter-hunk-context",
        "orphan",
        "pathspec-from-file",
        "source",
        "unified",
    ),
)
MOVES = {
    "apply": APPLY,
    "checkout": MOVE,
    "reset": MOVE,
    "restore": MOVE,
    "stash": MOVE,
    "switch": MOVE,
}
STAGING = {"3way", "cached", "index", "orphan"}
STASHES = {"apply", "branch", "pop"}
KEEPS = shell_looks.GIT_LOOKS | SYNTAX.keys() | {
    "archive",
    "branch",
    "cat-file",
    "check-ignore",
    "clean",
    "config",
    "describe",
    "diff-files",
    "diff-index",
    "diff-tree",
    "fetch",
    "for-each-ref",
    "format-patch",
    "hash-object",
    "ls-remote",
    "ls-tree",
    "merge-base",
    "name-rev",
    "push",
    "range-diff",
    "reflog",
    "remote",
    "rev-list",
    "rev-parse",
    "shortlog",
    "show-ref",
    "tag",
    "version",
    "worktree",
}


@dataclasses.dataclass(frozen=True)
class GitCall:
    name: str
    words: Sequence[Token]
    folders: frozenset[Path | None]
    inputs: Sequence[tuple[Token, Token]]
    filled: Callable[[str], str]
    texts: Sequence[str]
    runner: str

    def may_be(self, name: str) -> bool:
        return self.name == name or "$" in self.name


@dataclasses.dataclass(frozen=True)
class Commit:
    sides: list[Side]
    taken: set[str]
    messages: list[str]
    unread: bool


class Unread(ValueError):
    def __init__(self, unknown: str) -> None:
        super().__init__(f"The hook cannot tell {unknown}, {STAGE_FIRST}")


def tail(word: Token, start: int) -> Token:
    rest = Token(word[start:])
    rest.nested, rest.span = word.nested, word.span
    return rest


def letter_options(
    word: Token, syntax: Syntax, after: Iterator[Token]
) -> Iterator[tuple[str, Token]]:
    for end, letter in enumerate(word[1:], 2):
        option = syntax.letters.get(letter, letter)
        if option in JOINED:
            yield option, tail(word, end)
            return
        if option in syntax.valued:
            yield option, tail(word, end) or next(after, Token())
            return
        yield option, Token()


def long_option(word: Token, syntax: Syntax, after: Iterator[Token]) -> tuple[str, Token]:
    asked, equals, _ = word[2:].partition("=")
    known = (*syntax.flags, *syntax.valued)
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


def places(call: GitCall, root: Path) -> list[Path | None]:
    real = root.resolve()
    return [
        folder
        for folder in call.folders
        if folder is None or rules.place_in(real, folder.resolve()) is not None
    ]


def kept_message(call: GitCall, given: Mapping[str, Sequence[Token]], root: Path) -> str | None:
    reused = [*given.get("reuse-message", ()), *given.get("reedit-message", ())]
    replaced = [Token("HEAD")] if "amend" in given and "fixup" not in given else []
    asked = reused or replaced
    if not asked or not places(call, root):
        return None
    commit = f"{call.filled(asked[-1])}^{{commit}}"
    known = rules.git_says(root, *KNOWN, commit)
    return rules.git(root, "log", "-1", "--format=%B", commit) if known else None


def as_given(call: GitCall, word: Token) -> str:
    return call.texts[-1][slice(*word.span)] if word.nested else call.filled(word)


def opens(word: Token) -> bool:
    assigns = shell_looks.ASSIGNMENT.match(word) and not word.nested
    return word in shell_reader.KEYWORDS or bool(assigns)


def may_be_written(call: GitCall, source: Token) -> bool:
    name = os.path.basename(call.filled(source))
    for text in (*call.texts[:-1], call.texts[-1][:source.span[0]]):
        tokens, _ = shell_reader.attempt(text)
        for item in shell_reader.items(tokens):
            words = [] if isinstance(item, str) else list(itertools.dropwhile(opens, item))
            if not words or words[0] in TESTS or shell_looks.only_looks(words):
                continue
            raw = "\n".join(text[slice(*word.span)] + (word.body or "") for word in words)
            if name in raw or any(name in call.filled(word) for word in words):
                return True
    return False


def message_file(call: GitCall, source: Token, root: Path) -> str | None:
    operator = Token()
    if call.filled(source) == "-":
        if not call.inputs:
            return None
        operator, source = call.inputs[-1]
    if operator in shell_reader.HEREDOCS:
        return source.body
    if operator == "<<<":
        return as_given(call, source)
    name = call.filled(source)
    if "$" in name or may_be_written(call, source):
        return None
    paths = [(folder or root) / rules.from_home(name) for folder in call.folders]
    return next((path.read_text(errors="replace") for path in paths if path.is_file()), None)


def trailer(text: str) -> str:
    found = TRAILER.match(text)
    if found is None:
        return text.strip().removesuffix(":") + ":"
    return f"{found[1]}: {text[found.end():].strip()}"


def message(call: GitCall, root: Path) -> str | None:
    given, _ = options(call.words, COMMIT)
    if "message" in given:
        said: str | None = "\n\n".join(as_given(call, word) for word in given["message"])
    elif "file" in given:
        said = message_file(call, given["file"][-1], root)
    else:
        said = kept_message(call, given, root)
    lines = [trailer(as_given(call, word)) for word in given.get("trailer", ())]
    return said if said is None or not lines else "\n".join([said.rstrip("\n"), "", *lines])


def status_paths(folder: Path, name: str, untracked: str = "all") -> set[str]:
    asked = ("--porcelain", "-z", "--no-renames", f"--untracked-files={untracked}")
    listing = rules.git(folder, "status", *asked, "--", name)
    return {entry[3:] for entry in listing.split("\0") if entry}


def settled(call: GitCall, written: Iterable[str]) -> set[str]:
    found = set(written)
    unsure = next((name for name in sorted(found) if name.endswith((*UNSURE, UNREAD_PATCH))), None)
    if unsure is not None:
        raise Unread(f"which files this command writes for git {call.name} to take in: {unsure}")
    return found


def named(
    call: GitCall, name: str, folder: Path | None, root: Path, written: Iterable[str]
) -> set[str]:
    base, path = folder or root, rules.from_home(name)
    untracked = SYNTAX[call.name].untracked
    if folder is None and not path.is_absolute():
        raise Unread(f"which folder git {call.name} runs in, and so which file {name} is")
    if PATTERN.search(name):
        known = status_paths(base, name, untracked) if base.is_dir() else set[str]()
        return known.union(settled(call, written))
    place = base / path
    place = place.resolve() if place.is_dir() else place.parent.resolve() / place.name
    named_so = rules.place_in(root, place, citations.PLACES)
    if named_so is None:
        return set()
    if place.is_dir():
        sure = settled(call, written) if citations.reaches(named_so) else {*written}
        inside = {each for each in sure if rules.place_in(place, root / each)}
        around = {named_so for each in sure if rules.place_in(root / each, place)}
        return status_paths(place, ".", untracked) | inside | around
    return {named_so}


def taken_by(call: GitCall, root: Path, written: Iterable[str]) -> set[str]:
    folders = places(call, root)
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
        found = status_paths(root, ".", syntax.untracked) | settled(call, written)
    for name, folder in itertools.product(names, folders):
        found |= named(call, name, folder, root, written)
    return found


def taken_in(calls: Iterable[GitCall], root: Path, written: Iterable[str]) -> set[str]:
    real, changed = root.resolve(), set(written)
    asked = [call for call in calls if call.name in SYNTAX or call.may_be("commit")]
    return {path for call in asked for path in taken_by(call, real, changed)}


def another(name: str, root: Path) -> bool:
    if name in ("HEAD", "@"):
        return False
    return name == "-" or "$" in name or rules.git_says(root, *KNOWN, name)


def stages(call: GitCall, root: Path) -> bool:
    if call.name not in MOVES or call.runner:
        return call.name not in KEEPS
    ahead = itertools.takewhile(lambda word: word != "--", call.words)
    given, words = options(ahead, MOVES[call.name])
    sources = given.get("source", []) if "staged" in given else []
    named_first = {"apply": [], "restore": sources}.get(call.name, words[:1])
    names = [call.filled(word) for word in named_first]
    if call.name == "stash":
        return any("$" in name or name in STASHES for name in names)
    return bool(STAGING & given.keys()) or any(another(name, root) for name in names)


def parse_added(diff: str) -> set[int]:
    added: set[int] = set()
    for found in HUNK.finditer(diff):
        start = int(found.group(1))
        count = int(found.group(2) or "1")
        added.update(range(start, start + count))
    return added


def merging(root: Path) -> list[str]:
    noted = root / rules.git(root, "rev-parse", "--git-path", "MERGE_HEAD").strip()
    return noted.read_text().split() if noted.is_file() else []


def parents_of(calls: Iterable[GitCall], root: Path) -> list[str]:
    others = merging(root)
    amended = not others and any(
        "amend" in options(call.words, COMMIT)[0]
        for call in calls
        if call.may_be("commit") and places(call, root)
    )
    names = ["HEAD^@"] if amended else ["HEAD", *others]
    known = rules.git(root, "rev-parse", "--revs-only", *names).split()
    return known or [rules.git(root, "hash-object", "-t", "tree", "/dev/null").strip()]


def sides_of(root: Path, parents: Sequence[str]) -> list[Side]:
    first, *others = parents
    found: list[Side] = [(first, None)]
    for other in others:
        tree, clashing = rules.git_merge(root, first, other)
        found += [(tree, None), (other, clashing)]
    return found


def read(calls: Sequence[GitCall], root: Path, written: Iterable[str]) -> Commit:
    commits = [at for at, call in enumerate(calls) if call.may_be("commit")]
    if not commits:
        raise Unread("which files the text that names git commit stages")
    for call in calls[:commits[-1]]:
        if places(call, root) and stages(call, root):
            raise Unread(f"what git {call.name} leaves staged")
    said = [message(calls[at], root) for at in commits]
    messages = list(dict.fromkeys(filter(None, said)))
    sides = sides_of(root, parents_of(calls, root))
    return Commit(sides, taken_in(calls, root, written), messages, None in said)


def difference(root: Path, path: str, bases: Iterable[str], *how: str) -> str:
    asked = ("diff", "-U0", *how)
    diffs = (rules.git(root, *asked, base, "--", rules.literal(path)) for base in bases)
    return next(filter(None, diffs), "")


def worktree_entry(root: Path, path: str, bases: Iterable[str]) -> citations.Entry:
    full = root / path
    content = full.read_text(errors="replace") if full.is_file() else None
    known = rules.git_says(root, "ls-files", "--error-unmatch", "--", rules.literal(path))
    if content is not None and not known:
        diff = "".join("+" + line + "\n" for line in content.splitlines())
        return (path, content, set(range(1, content.count("\n") + 2)), diff)
    diff = difference(root, path, bases)
    return (path, content, parse_added(diff), diff)


def staged(root: Path, commit: Commit) -> list[tuple[str, str, str]]:
    return [
        (path, base, state)
        for base, only in commit.sides
        for path, state in rules.git_states(root, "--cached", "--diff-filter=u", base).items()
        if only is None or path in only
    ]


def entries(root: Path, commit: Commit) -> list[citations.Entry]:
    states = {path: state for path, _, state in staged(root, commit)}
    found: list[citations.Entry] = []
    for path in sorted(states.keys() | commit.taken):
        bases = [base for base, only in commit.sides if only is None or path in only]
        if path in commit.taken:
            found.append(worktree_entry(root, path, bases))
            continue
        content = None if states[path] == "D" else rules.git(root, "show", f":{path}")
        diff = difference(root, path, bases, "--cached")
        found.append((path, content, parse_added(diff), diff))
    return found
