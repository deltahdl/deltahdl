import ast
import dataclasses
import os
import re
import shlex
import warnings
from collections.abc import Callable, Iterable, Iterator, Sequence

import program_writes
import shell_reader
import source_reach
from program_writes import COVERED, REMOVED, WRITTEN, Target
from python_values import UNKNOWN, Values
from shell_reader import Token
from shell_steps import Shell

ON_FIRST = {
    **dict.fromkeys(("os.remove", "os.unlink", "os.rmdir", "os.removedirs"), REMOVED),
    "os.truncate": WRITTEN,
    "shutil.rmtree": COVERED,
}
ONTO = {"os.link", "os.symlink", "shutil.copy", "shutil.copy2", "shutil.copyfile"}
AWAY = {"os.rename", "os.renames", "os.replace", "shutil.move"}
TREES = {"shutil.copytree"}
OPENS = {
    *("bz2.open", "codecs.open", "gzip.open", "io.open", "lzma.open", "open", "os.fdopen"),
    *("os.open", "tarfile.open", "zipfile.ZipFile"),
}
IN_PLACE = {"fileinput.input", "fileinput.FileInput"}
FOLDERS = {"os.chdir", "contextlib.chdir"}
RUNS = {
    *("os.popen", "os.system", "subprocess.Popen", "subprocess.call", "subprocess.check_call"),
    *("subprocess.check_output", "subprocess.getoutput", "subprocess.run"),
}
ON_ITSELF = {
    "hardlink_to": WRITTEN,
    "rmdir": REMOVED,
    "symlink_to": WRITTEN,
    "touch": WRITTEN,
    "unlink": REMOVED,
    "write_bytes": WRITTEN,
    "write_text": WRITTEN,
}
CHANGES = re.compile(r"(?:[wax][bt]?\+?[bt]?|r[bt]?\+[bt]?)(?:[:|]\w*)?")
PYTHON = re.compile(r"python(?:3(?:\.\d+)?)?")
CODE = re.compile(r"-[a-zA-Z]*c")
VALUED = {"-W", "-X"}
BARE = re.compile(r"\$(\w+)")
ESCAPED = "\0"


@dataclasses.dataclass(frozen=True)
class Script:
    targets: Sequence[Target]
    commands: Sequence[str]


def argument(call: ast.Call, place: int, *names: str) -> list[ast.expr]:
    named = [each.value for each in call.keywords if each.arg in names]
    return named or call.args[place:][:1]


class Reader:

    def __init__(self, values: Values) -> None:
        self.values = values

    def each(self, wanted: Iterable[ast.expr]) -> list[str]:
        return [text for value in wanted for text in sorted(self.values.texts(value))]

    def put(self, call: ast.Call, name: str) -> Iterator[Target]:
        sources = self.each(argument(call, 0, "src"))
        if name in AWAY:
            yield from (Target(source, REMOVED) for source in sources)
        inner = program_writes.contents(sources) if name in TREES else sources
        for path in self.each(argument(call, 1, "dst")):
            yield Target(path, sources=inner)

    def opened(self, paths: Iterable[ast.expr], modes: Iterable[str]) -> Iterator[Target]:
        if any(CHANGES.fullmatch(mode) for mode in modes):
            yield from map(Target, self.each(paths))

    def edited(self, call: ast.Call) -> Iterator[Target]:
        flags = [each.value for each in call.keywords if each.arg == "inplace"]
        if any(not isinstance(flag, ast.Constant) or flag.value for flag in flags):
            files = argument(call, 0, "files") or [ast.Subscript(self.values.argv, ast.Slice())]
            for value in files:
                known = self.each([value])
                listed = [*self.values.found(value, (None,))] if known == [UNKNOWN] else []
                yield from map(Target, self.each(filter(None, listed)) or known)

    def by_method(self, call: ast.Call, itself: ast.expr, method: str) -> Iterator[Target]:
        if method in ON_ITSELF:
            yield from (Target(path, ON_ITSELF[method]) for path in self.each([itself]))
        elif method in ("rename", "replace") and len(call.args) + len(call.keywords) == 1:
            onto = argument(call, 0, "target")
            yield from (Target(path, REMOVED) for path in self.each([itself] if onto else []))
            yield from map(Target, self.each(onto))
        elif method == "open":
            yield from self.opened([itself], self.each(argument(call, 0, "mode")))
        elif method == "extractall":
            for path in self.each(argument(call, 0, "path")) or ["."]:
                yield Target(path, sources=[source_reach.ANY])

    def targets(self, call: ast.Call) -> Iterator[Target]:
        name = self.values.called(call.func)
        if name in ON_FIRST:
            for path in self.each(argument(call, 0, "path")):
                yield Target(path, ON_FIRST[name])
        elif name in ONTO | AWAY | TREES:
            yield from self.put(call, name)
        elif name in OPENS:
            modes = self.each(argument(call, 1, "mode"))
            unsure = ["w" for mode in modes if UNKNOWN in mode]
            yield from self.opened(argument(call, 0, "file"), [*modes, *unsure])
        elif name in IN_PLACE:
            yield from self.edited(call)
        elif isinstance(call.func, ast.Attribute):
            yield from self.by_method(call, call.func.value, call.func.attr)

    def commands(self, call: ast.Call) -> Iterator[str]:
        for value in argument(call, 0, "args", "command"):
            for chosen in self.values.spread(value):
                yield from self.command(call, chosen)

    def command(self, call: ast.Call, value: ast.expr) -> Iterator[str]:
        words = list(self.values.found(value, (None,)))
        whole = self.each([value])
        if whole == [UNKNOWN] and any(words):
            said = [self.each([word]) if word else [UNKNOWN] for word in words]
            whole = [" ".join(quoted(each) for texts in said for each in texts)]
        folders = [each.value for each in call.keywords if each.arg == "cwd"]
        moves = [f"cd {quoted(folder)} && " for folder in self.each(folders)]
        yield from (move + command for move in moves or [""] for command in whole)


def quoted(word: str) -> str:
    return f'"{word}"' if UNKNOWN in word else shlex.quote(word)


def read(text: str, argv: Sequence[str], environ: Callable[[str], str]) -> Script | None:
    try:
        with warnings.catch_warnings(action="ignore"):
            tree = ast.parse(text)
    except (SyntaxError, ValueError):
        return None
    reader = Reader(Values(tree, argv, environ))
    calls = [(call, reader.values.called(call.func)) for call in reader.values.calls]
    folders = [path for call, name in calls if name in FOLDERS for path in reader.each(call.args)]
    found = [target for call, _ in calls for target in reader.targets(call)]
    placed = [
        dataclasses.replace(target, path=os.path.join(folder, target.path))
        for folder in ("", *folders)
        for target in found
    ]
    runs = [command for call, name in calls if name in RUNS for command in reader.commands(call)]
    return Script(placed, runs)


def braced(text: str) -> str:
    return BARE.sub(r"${\1}", text.replace("\\$", ESCAPED))


def expanded(operator: str, word: Token, shell: Shell) -> list[str]:
    heredoc = operator in shell_reader.HEREDOCS
    if heredoc and (word.quoted or word.body is None):
        return shell.fed(operator, word) or []
    held = Token(braced(word.body or "")) if heredoc else word
    told = [shell.variables.filled(way[0]) for way in shell.variables.ways([held])]
    if heredoc or operator == "<<<":
        return [text.replace(ESCAPED, "$") for text in told]
    return [text for name in told for text in shell.read(name) or ()]


def given(
    words: Sequence[Token], shell: Shell, piped: Callable[[Shell], Iterable[str]]
) -> Script | None:
    if not words or not PYTHON.fullmatch(os.path.basename(words[0])):
        return None
    fill = shell.variables.filled
    said = [fill(word) for word in words[1:]]
    while said and said[0].startswith("-") and said[0] != "-" and not CODE.fullmatch(said[0]):
        said = said[2 if said[0] in VALUED else 1:]
    if said and CODE.fullmatch(said[0]):
        texts, argv = said[1:2], ["-c", *said[2:]]
    elif said and said[0] != "-":
        return None
    else:
        texts = [text for each in shell.command.inputs for text in expanded(*each, shell)]
        texts += piped(shell)
        argv = ["-", *said[1:]]
    read_in = [read(text, argv, lambda name: fill(f"${{{name}}}")) for text in texts]
    known = [script for script in read_in if script is not None]
    return Script(
        [target for script in known for target in script.targets],
        [command for script in known for command in script.commands],
    )
