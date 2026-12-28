import dataclasses
import os
import re
from collections.abc import Iterable, Iterator, Sequence

import git_trees
import script_files
import script_writes
import shell_reader
import shell_steps
import shell_variables
from python_values import UNKNOWN
from script_files import ScriptFile
from shell_reader import Token
from shell_steps import Running, Shell

SCRIPT_FLAG = re.compile(r"-[a-z]*c")
TYPED = "-s"


def started(text: str, shell: Shell, script: ScriptFile | None) -> tuple[Shell, list[Token]]:
    tokens, _ = shell_reader.attempt(text)
    known, files = shell_variables.Variables(tokens), shell.command.files
    known.handed = True
    opened = files.opened
    if script:
        known.args = [str(script.path), *script.args]
        opened |= {script.path}
    files = dataclasses.replace(files, opened=opened, begun=files.begun | {text})
    inner = type(shell)(shell.command.cwds, shell.seen, shell.root, known)
    inner.command = Running(set(), files=files)
    return inner, tokens


def handed_on(words: Sequence[Token], shell: Shell) -> list[str]:
    ways = shell.variables.ways(words)
    return [*dict.fromkeys(text for way in ways for text in handed_by(way, shell))]


def handed_by(words: Sequence[Token], shell: Shell) -> list[str]:
    name, *rest = [shell.variables.filled(word) for word in words] or [""]
    name = os.path.basename(name)
    if name == "eval":
        return shell.fresh([" ".join(rest), *within(words[1:], shell)])
    if name == "git":
        return git_trees.runs(words[1:])
    if name in script_files.SHELLS:
        flags = [place for place, word in enumerate(rest) if SCRIPT_FLAG.fullmatch(word)]
        if not flags:
            args = [name, *rest[rest.index(TYPED) + 1:]] if TYPED in rest else []
            return with_words(taken_in(shell), args, shell)
        text = slice(flags[0] + 1, flags[0] + 2)
        found = [*rest[text], *within(words[1:][text], shell)]
        return with_words(found, rest[text.stop:], shell)
    return python_runs(words, shell)


def with_words(texts: Sequence[str], args: Sequence[str], shell: Shell) -> list[str]:
    placed = [each for text in texts for each in shell_variables.with_words(text, args)]
    return shell.fresh([*texts, *placed])


def within(words: Iterable[Token], shell: Shell) -> list[str]:
    return [text for word in words for text in script_files.outputs(word, shell)]


def handed_over(shell: Shell) -> list[str]:
    return [*script_files.let_in(shell), *script_files.piped_in(shell)]


def taken_in(shell: Shell) -> list[str]:
    return shell.fresh([*redirected(shell), *handed_over(shell)])


def redirected(shell: Shell) -> list[str]:
    as_written = [text for given in shell.stdin_texts() for text in given or ()]
    same = {*as_written, *map(script_writes.braced, as_written)}
    inputs = shell.command.inputs
    filled = [text for each in inputs for text in script_writes.expanded(*each, shell)]
    return shell.fresh([*as_written, *(text for text in filled if text not in same)])


def python_runs(words: Sequence[Token], shell: Shell) -> list[str]:
    script = script_writes.given(words, shell, handed_over)
    return shell.fresh(script.commands if script else ())


def in_files(words: Sequence[Token], shell: Shell) -> Iterator[tuple[str, ScriptFile]]:
    for file in script_files.given(words, shell):
        if file.program in script_files.SHELLS | script_files.INSIDE:
            yield file.text, file
        elif file.program not in script_files.OTHERS:
            argv = [str(file.path), *file.args]
            read = script_writes.read(file.text, argv, lambda _: UNKNOWN)
            for command in read.commands if read else ():
                yield command, file


def every_run(shell: Shell, tokens: Iterable[Token]) -> Iterator[tuple[Shell, Sequence[Token]]]:
    for at, targets, readings in shell_steps.steps(shell, tokens):
        script_files.keep(targets, readings, at)
        for words in readings:
            yield at, words
            yield from inner_runs(words, at)


def inner_runs(words: Sequence[Token], shell: Shell) -> Iterator[tuple[Shell, Sequence[Token]]]:
    for text in handed_on(words, shell):
        yield from every_run(*started(text, shell, None))
    for text, script in in_files(words, shell):
        yield from every_run(*started(text, shell, script))
