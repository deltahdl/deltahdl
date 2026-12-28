import dataclasses
import itertools
import os
import re
from collections.abc import Iterable, Iterator, Sequence
from pathlib import Path
from typing import Self

import decisions
import rules
import shell_looks
import shell_reader
import shell_variables
from shell_reader import Token

State = tuple[Path | None, str]
Texts = list[list[str] | None]
FOLDER_CHANGES = {"cd", "pushd", "popd"}
SHELL_CHANGES = {"source", ".", "eval"}
BACK = "-"
GATES = {"&&": "fail", "||": "ok"}
ASSIGNMENT = re.compile(r"^\w+=")
UNKNOWN = "$"
RUNNERS = {
    "env": ("aCPu", 0),
    "sudo": ("CDghpRrTtUu", 0),
    "command": ("", 0),
    "builtin": ("", 0),
    "nohup": ("", 0),
    "setsid": ("", 0),
    "time": ("fo", 0),
    "nice": ("n", 0),
    "exec": ("a", 0),
    "caffeinate": ("tw", 0),
    "stdbuf": ("eio", 0),
    "timeout": ("ks", 1),
    "gtimeout": ("ks", 1),
}
FOLDER_OPTION = re.compile(r"-[a-z0]*[CD]|--ch")
SPLIT_OPTION = re.compile(r"-[0iv]*S|--s")


def option_widths(word: str, valued: str) -> tuple[int, ...]:
    if not word.startswith("-") or word == "--" or word.startswith("--") and "=" in word:
        return (1,)
    if word.startswith("--"):
        return (1, 2)
    at = next((at for at, letter in enumerate(word) if letter in valued), None)
    return (2,) if at == len(word) - 1 else (1,)


def program_starts(args: Sequence[str], valued: str) -> list[int]:
    waiting = {0}
    starts: set[int] = set()
    while waiting:
        at = min(waiting)
        waiting.remove(at)
        if at < len(args) and (args[at].startswith("-") or ASSIGNMENT.match(args[at])):
            waiting |= {at + width for width in option_widths(args[at], valued)}
        else:
            starts.add(min(at, len(args)))
    return sorted(starts)


def program_readings(args: Sequence[Token]) -> list[Sequence[Token]]:
    while args and (args[0] in shell_reader.KEYWORDS or ASSIGNMENT.match(args[0])):
        args = args[1:]
    name = os.path.basename(args[0]) if args else ""
    if name not in RUNNERS:
        return [args]
    valued, positional = RUNNERS[name]
    readings: list[Sequence[Token]] = []
    for start in program_starts(args[1:], valued):
        if name == "env" and any(SPLIT_OPTION.match(word) for word in args[1:1 + start]):
            readings.append([Token(UNKNOWN)])
        else:
            readings += program_readings(args[1 + start + positional:])
    return readings


def program_calls(tokens: Iterable[Token]) -> Iterator[decisions.Call]:
    for item in shell_reader.items(tokens):
        if isinstance(item, str) or not item:
            continue
        for inner in [tokens for word in item for tokens in word.nested]:
            yield from program_calls(inner)
        args, targets, inputs = shell_reader.split_redirects(item)
        for words in program_readings(args):
            yield words, targets, inputs


def program_words(tokens: Iterable[Token]) -> Iterator[Sequence[Token]]:
    return (words for words, _, _ in program_calls(tokens))


def changes_folder(args: Sequence[Token], readings: Iterable[Sequence[Token]]) -> bool:
    return any(FOLDER_OPTION.match(word) for word in args[:len(args) - min(map(len, readings))])


def folder_targets(
    words: Sequence[Token], variables: shell_variables.Variables
) -> set[Path | str | None]:
    name = os.path.basename(words[0])
    rest = [word for word in words[1:] if word == "-" or not word.startswith("-")]
    if name == "cd" and not rest:
        return {Path.home()}
    if name == "popd" or not rest or rest[0] == BACK or rest[0].startswith("+"):
        return {BACK}
    return {
        folder_named(text, rest[0].quoted)
        for way in variables.ways(rest[:1])
        for text in variables.expanded(way[0])
    }


def folder_named(text: str, quoted: bool) -> Path | None:
    if not text and not quoted:
        return Path.home()
    return None if "$" in text else rules.from_home(text)


def moved(cwd: Path | None, target: Path | None) -> Path | None:
    if target is not None and (target.is_absolute() or cwd is not None):
        return Path(os.path.normpath((cwd or Path("/")) / target))
    return None


@dataclasses.dataclass(frozen=True)
class Files:
    texts: dict[Path, list[str]] = dataclasses.field(default_factory=dict)
    opened: frozenset[Path] = frozenset()
    begun: frozenset[str] = frozenset()
    printing: dict[Path, list["Shell"]] = dataclasses.field(default_factory=dict)
    copied: dict[Path, list[Path]] = dataclasses.field(default_factory=dict)


@dataclasses.dataclass(frozen=True)
class Running:
    cwds: set[Path | None]
    inputs: Sequence[tuple[Token, Token]] = ()
    words: Sequence[Token] = ()
    piped: Sequence["Running"] = ()
    files: Files = dataclasses.field(default_factory=Files)


class Shell:

    def __init__(
        self,
        cwds: Iterable[Path | None],
        seen: Iterable[Path | None],
        root: Path,
        variables: shell_variables.Variables,
    ) -> None:
        self.root = root
        self.variables = variables
        self.states = {(cwd, "any") for cwd in cwds}
        self.seen = set(seen)
        self.groups: list[tuple[set[State], set[Path | None]]] = []
        self.operator = ";"
        self.command = Running(set())

    @classmethod
    def first(cls, tokens: Iterable[Token], cwd: Path, root: Path) -> Self:
        start = Path(os.path.normpath(cwd))
        given = shell_variables.Variables(tokens)
        return cls({start}, {start}, Path(os.path.normpath(root)), given)

    def holds(self, path: Path | None) -> bool:
        return path is not None and rules.place_in(self.root, path) is not None

    def meant(self, text: str) -> list[tuple[str, Path | None]]:
        texts = [each for each in sorted(self.variables.expanded(text)) if each]
        return [*itertools.product(texts, self.command.cwds)]

    def inside(self) -> Self:
        cwds = {cwd for cwd, _ in self.running()}
        inner = type(self)(cwds, self.seen, self.root, self.variables)
        inner.command = self.command
        return inner

    def at(self, command: Running) -> Self:
        inner = self.inside()
        inner.command = command
        return inner

    def fresh(self, texts: Iterable[str]) -> list[str]:
        return [text for text in dict.fromkeys(texts) if text not in self.command.files.begun]

    def running(self) -> set[State]:
        return {state for state in self.states if state[1] != GATES.get(self.operator)}

    def follow(self, token: str) -> None:
        if token == "(":
            running = self.running()
            self.groups.append((self.states - running, {cwd for cwd, _ in running}))
            self.states, self.operator = running, ";"
        elif token == ")" and self.groups:
            skipped, cwds = self.groups.pop()
            statuses = {status for _, status in self.states}
            self.states = skipped | {(cwd, status) for cwd in cwds for status in statuses}
        elif token != ")":
            self.operator = token

    def step(
        self, words: Sequence[Token], inputs: Sequence[tuple[Token, Token]], negated: bool
    ) -> None:
        running = self.running()
        cwds = {cwd for cwd, _ in running}
        joined = self.operator in shell_looks.PIPES
        piped = (*self.command.piped, self.command) if joined else ()
        self.command = Running(cwds, inputs, words, piped, self.command.files)
        name = os.path.basename(words[0]) if words else ""
        after: set[State] = {(cwd, "any") for cwd in cwds}
        if name in SHELL_CHANGES and cwds:
            after.add((None, "any"))
        if name in FOLDER_CHANGES:
            after = self.after_move(words, cwds)
        if negated:
            after = {(cwd, "any") for cwd, _ in after}
        self.states = (self.states - running) | after
        self.seen |= {cwd for cwd, _ in after}

    def after_move(self, words: Sequence[Token], cwds: set[Path | None]) -> set[State]:
        targets = folder_targets(words, self.variables)
        landed = {
            moved(cwd, target)
            for target in targets
            if not isinstance(target, str)
            for cwd in cwds
        }
        landed |= self.seen if BACK in targets else set()
        return {(cwd, "fail") for cwd in cwds} | {(cwd, "ok") for cwd in landed if cwds}

    def read(self, name: str) -> list[str] | None:
        files = []
        for cwd in self.command.cwds:
            if cwd is None and not rules.from_home(name).is_absolute():
                return None
            files.append((cwd or self.root) / rules.from_home(name))
        texts = [path.read_text(errors="replace") for path in files if path.is_file()]
        return texts or None

    def stdin_texts(self) -> Texts:
        return [self.fed(operator, word) for operator, word in self.command.inputs]

    def fed(self, operator: str, word: Token) -> list[str] | None:
        if operator in shell_reader.HEREDOCS:
            return None if word.nested or word.body is None else [word.body]
        if operator == "<<<":
            return None if "$" in word else [word]
        return self.read(word)


def steps(
    shell: Shell, tokens: Iterable[Token]
) -> Iterator[tuple[Shell, Sequence[Token], Sequence[Sequence[Token]]]]:
    for item in shell_reader.items(tokens):
        if isinstance(item, str):
            shell.follow(item)
        elif item:
            for inner in [tokens for word in item for tokens in word.nested]:
                yield from steps(shell.inside(), inner)
            args, targets, inputs = shell_reader.split_redirects(item)
            readings = program_readings(args)
            shell.step(readings[0], inputs, "!" in args)
            yield shell, targets, []
            if changes_folder(args, readings):
                shell.command = dataclasses.replace(
                    shell.command, cwds={None for _ in shell.command.cwds}
                )
            yield shell, [], readings
