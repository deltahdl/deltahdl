import dataclasses
import os
import re
from collections.abc import Iterator, Sequence
from pathlib import Path

import rules
import script_writes
from shell_reader import Token
from shell_steps import Shell

SHELLS = {"bash", "dash", "ksh", "sh", "zsh"}
INSIDE = {".", "source"}
KEPT = (".claude/hooks", ".claude/scripts", "scripts")
CODE = re.compile(r"-[a-zA-Z0-9]*[ceE]|-m|-s")
OTHERS = {"node", "perl", "ruby"}
VALUED = {**dict.fromkeys(SHELLS, {"-O", "-o"}), **dict.fromkeys(OTHERS, {"-C", "-I", "-r"})}
FIRST_LINE = re.compile(r"#!\s*(?:\S*/env\s+(?:-S\s+)?)?(?:\S*/)?([\w.+-]+)")
PRINTS = {"cat", "echo", "printf", "tee"}


@dataclasses.dataclass(frozen=True)
class ScriptFile:
    program: str
    path: Path
    args: Sequence[str]
    text: str


def reads(program: str) -> bool:
    return program in SHELLS | INSIDE | OTHERS or bool(script_writes.PYTHON.fullmatch(program))


def named(program: str, words: Sequence[str]) -> Sequence[str]:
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
    for way in shell.variables.ways(words):
        yield from run_by([shell.variables.filled(word) for word in way], shell)


def run_by(said: Sequence[str], shell: Shell) -> Iterator[ScriptFile]:
    program = os.path.basename(said[0]) if said else ""
    itself = "/" in "".join(said[:1]) and not reads(program)
    rest = said if itself else named(program, said[1:]) if reads(program) else []
    for path in places(rest[0], shell) if rest else ():
        if kept(path, shell.root) or path in shell.command.files.opened:
            continue
        for text in [*shell.command.files.texts.get(path, []), *on_disk(path)]:
            first = FIRST_LINE.match(text)
            runs = (first[1] if first else "sh") if itself else program
            if reads(runs):
                yield ScriptFile(runs, path, rest[1:], text)


def printed(words: Sequence[str], shell: Shell) -> list[str]:
    name = os.path.basename(words[0]) if words else ""
    if name in ("echo", "printf"):
        said = " ".join(map(shell.variables.filled, words[1:]))
        return [said.replace("\\n", "\n")]
    inputs = shell.command.inputs if name in PRINTS else ()
    return [text for each in inputs for text in script_writes.expanded(*each, shell)]


def keep(targets: Sequence[Token], readings: Sequence[Sequence[Token]], shell: Shell) -> None:
    into: list[Token] = [*targets]
    for words in readings:
        if words and os.path.basename(words[0]) == "tee":
            into += [word for word in words[1:] if not word.startswith("-")]
    texts = printed(shell.command.words, shell) if into else []
    for name in into:
        for path in places(shell.variables.filled(name), shell):
            shell.command.files.texts.setdefault(path, []).extend(texts)
