import dataclasses
import os
import re
from collections.abc import Iterator, Sequence
from pathlib import Path

import program_writes
import rules
import script_writes
import shell_reader
import shell_steps
import shell_variables
from shell_reader import Token
from shell_steps import Shell

SHELLS = {"bash", "dash", "ksh", "sh", "zsh"}
INSIDE = {".", "source"}
KEPT = (".claude/hooks", ".claude/scripts", "scripts")
CODE = re.compile(r"-[a-zA-Z0-9]*[ceE]|-m|-s")
OTHERS = {"node", "perl", "ruby"}
VALUED = {**dict.fromkeys(SHELLS, {"-O", "-o"}), **dict.fromkeys(OTHERS, {"-C", "-I", "-r"})}
FIRST_LINE = re.compile(r"#!\s*(?:\S*/env\s+(?:-S\s+)?)?(?:\S*/)?([\w.+-]+)")
SHOWS = {"cat", "grep", "head", "sed", "tac", "tail"}
COPIES = {"cp", "ditto", "install", "ln", "mv", "rsync"}
PRINTS = SHOWS | {"echo", "printf", "tee"}


@dataclasses.dataclass(frozen=True)
class ScriptFile:
    program: str
    path: Path
    args: Sequence[str]
    text: str


def reads(program: str) -> bool:
    return program in SHELLS | INSIDE | OTHERS or bool(script_writes.PYTHON.fullmatch(program))


def named[Word: str](program: str, words: Sequence[Word]) -> Sequence[Word]:
    valued, rest = VALUED.get(program, script_writes.VALUED), list(words)
    while rest and rest[0].startswith("-"):
        if rest[0] == "-" or CODE.fullmatch(rest[0]):
            return []
        rest = rest[2 if rest[0] in valued else 1:]
    return rest


def places(name: str, shell: Shell) -> Iterator[Path]:
    for cwd in shell.command.cwds:
        path = rules.from_home(name)
        if "$" not in name and (cwd is not None or path.is_absolute()):
            yield Path(os.path.normpath((cwd or shell.root) / path))


def on_disk(path: Path) -> list[str]:
    if not path.is_file():
        return []
    with path.open("rb") as file:
        if b"\0" in file.read(1024):
            return []
    return [path.read_text(errors="replace")]


def kept(path: Path, root: Path) -> bool:
    return any(path.is_relative_to(root / folder) for folder in KEPT)


def given(words: Sequence[Token], shell: Shell) -> Iterator[ScriptFile]:
    for script in found(words, shell):
        yield script
        if script.program in SHELLS | INSIDE and shell_variables.WHOLE.search(script.text):
            for text in shell_variables.with_words(script.text, [str(script.path), *script.args]):
                yield dataclasses.replace(script, text=text)


def found(words: Sequence[Token], shell: Shell) -> Iterator[ScriptFile]:
    for way in shell.variables.ways(words):
        yield from run_by([shell.variables.filled(word) for word in way], shell)
    yield from substituted(words, shell)


def substituted(words: Sequence[Token], shell: Shell) -> Iterator[ScriptFile]:
    fill = shell.variables.filled
    program = os.path.basename(fill(words[0])) if words else ""
    given_to = named(program, words[1:]) if reads(program) else []
    if given_to and shell_reader.PROCESS_FILE in given_to[0]:
        for text in shell.fresh(outputs(given_to[0], shell)):
            yield ScriptFile(program, Path(given_to[0]), [*map(fill, given_to[1:])], text)


def run_by(said: Sequence[str], shell: Shell) -> Iterator[ScriptFile]:
    program = os.path.basename(said[0]) if said else ""
    itself = "/" in "".join(said[:1]) and not reads(program)
    rest = said if itself else named(program, said[1:]) if reads(program) else []
    for path in places(rest[0], shell) if rest else ():
        if path in shell.command.files.opened:
            continue
        for text in dict.fromkeys(texts_at(path, shell)):
            first = FIRST_LINE.match(text)
            runs = (first[1] if first else "sh") if itself else program
            if reads(runs):
                yield ScriptFile(runs, path, rest[1:], text)


def texts_at(path: Path, shell: Shell, passed: frozenset[Path] = frozenset()) -> Iterator[str]:
    if path in passed or kept(path, shell.root):
        return
    files = shell.command.files
    yield from files.texts.get(path, [])
    yield from on_disk(path)
    for printing in files.printing.get(path, []):
        yield from put_out(printing, passed | {path})
    for onto in (path, *path.parents):
        for source in files.copied.get(onto, []):
            yield from texts_at(source / path.relative_to(onto), shell, passed | {path})


def let_in(shell: Shell, passed: frozenset[Path] = frozenset()) -> Iterator[str]:
    for operator, word in shell.command.inputs:
        yield from outputs(word, shell, passed)
        if operator == "<":
            for path in called([word], shell):
                yield from texts_at(path, shell, passed)


def called(words: Sequence[Token], shell: Shell) -> Iterator[Path]:
    for way in shell.variables.ways(words):
        for name in map(shell.variables.filled, way):
            yield from places(name, shell)


def shown(words: Sequence[Token], shell: Shell) -> Iterator[Path]:
    if words and os.path.basename(shell.variables.filled(words[0])) in SHOWS:
        yield from called(words[1:], shell)


def outputs(word: Token, shell: Shell, passed: frozenset[Path] = frozenset()) -> Iterator[str]:
    for inner in word.nested:
        for at, _, readings in shell_steps.steps(shell.inside(), inner):
            if readings:
                yield from put_out(at, passed)


def put_out(shell: Shell, passed: frozenset[Path] = frozenset()) -> Iterator[str]:
    yield from piped_in(shell, passed)
    yield from printed(shell.command.words, shell)
    for path in shown(shell.command.words, shell):
        yield from texts_at(path, shell, passed)
    for word in shell.command.words:
        yield from outputs(word, shell, passed)
    if os.path.basename("".join(shell.command.words[:1])) in PRINTS:
        yield from let_in(shell, passed)


def piped_in(shell: Shell, passed: frozenset[Path] = frozenset()) -> Iterator[str]:
    for command in shell.command.piped:
        yield from put_out(shell.at(dataclasses.replace(command, piped=())), passed)


def printed(words: Sequence[str], shell: Shell) -> list[str]:
    name = os.path.basename(words[0]) if words else ""
    if name in ("echo", "printf"):
        said = " ".join(map(shell.variables.filled, words[1:]))
        return [said.replace("\\n", "\n")]
    inputs = shell.command.inputs if name in PRINTS else ()
    return [text for each in inputs for text in script_writes.expanded(*each, shell)]


def copy(words: Sequence[Token], shell: Shell) -> None:
    name, copied = os.path.basename(words[0]), shell.command.files.copied
    for target in program_writes.targets(name, words[1:]):
        for source in target.sources:
            for into in (target.path, *program_writes.landed(target.path, [source])):
                for path in places(into, shell):
                    beside = [Path(os.path.normpath(path.parent / source))] if name == "ln" else []
                    copied.setdefault(path, []).extend([*places(source, shell), *beside])


def keep(targets: Sequence[Token], readings: Sequence[Sequence[Token]], shell: Shell) -> None:
    into: list[Token] = [*targets]
    for words in readings:
        name = os.path.basename(words[0]) if words else ""
        if name == "tee":
            into += [word for word in words[1:] if not word.startswith("-")]
        for way in shell.variables.ways(words) if name in COPIES else ():
            copy([Token(shell.variables.filled(word)) for word in way], shell)
    texts = printed(shell.command.words, shell) if into else []
    for name in into:
        for path in places(shell.variables.filled(name), shell):
            shell.command.files.texts.setdefault(path, []).extend(texts)
            shell.command.files.printing.setdefault(path, []).append(shell.inside())
