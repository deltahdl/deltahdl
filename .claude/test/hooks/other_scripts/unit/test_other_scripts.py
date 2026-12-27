from pathlib import Path

import pytest

import other_scripts
import shell_reader
import shell_steps
from program_writes import COVERED
from shell_steps import Shell


def named(command: str) -> list[tuple[str, str]]:
    tokens, _ = shell_reader.attempt(command)
    shell = Shell.first(tokens, Path("/work"), Path("/work"))
    return [
        (target.path, target.kind)
        for at, _, readings in shell_steps.steps(shell, tokens)
        for words in readings
        for target in other_scripts.given(words, at)
    ]


@pytest.mark.parametrize(("text", "expected"), [
    ("fs.writeFileSync('a', 'b')", ["a"]),
    ("require('fs').writeFileSync('a', '')", ["a"]),
    ("fs.promises.writeFile(`a`, '')", ["a"]),
    ("fs.appendFile(\"a\", '')", ["a"]),
    ("fs.createWriteStream('a')", ["a"]),
    ("fs.rmSync('a')", ["a"]),
    ("fs.unlinkSync('a')", ["a"]),
    ("fs.truncateSync('a')", ["a"]),
    ("fs.copyFileSync('a', 'b')", ["a", "b"]),
    ("fs.renameSync('a', 'b')", ["a", "b"]),
    ("fs.openSync('a', 'r+')", ["a"]),
    ("const p = 'a'; fs.writeFileSync(p, 'b')", ["a", "b"]),
    ("const p = 'a'; fs.renameSync('b', p)", ["a", "b"]),
    ("fs.writeFileSync('a', fs.readFileSync('b'))", ["a"]),
    ("File.write('a', 'b')", ["a"]),
    ("File.write 'a', 'b'", ["a"]),
    ("IO.binwrite('a', '')", ["a"]),
    ("File.delete('a')", ["a"]),
    ("File.rename('a', 'b')", ["a", "b"]),
    ("File.open('a', 'w')", ["a"]),
    ("File.open('a', 'w:utf-8')", ["a"]),
    ("File.open(p, 'w')", ["w"]),
    ("FileUtils.rm_rf('a')", ["a"]),
    ("FileUtils.touch('a')", ["a"]),
    ("FileUtils.mv('a', 'b')", ["a", "b"]),
    ("open(F, '>', 'a')", ["a"]),
    ("open(my $f, '>>:utf8', 'a')", ["a"]),
    ("open(F, '+<', 'a')", ["a"]),
    ("open(F, '>a')", ["a"]),
    ("open F, '>a'", ["a"]),
    ("$p = 'a'; open(F, '>', $p)", ["a", ">"]),
    ("sysopen(F, 'a', O_WRONLY)", ["a"]),
    ("unlink 'a'", ["a"]),
    ("unlink(q(a))", ["a"]),
    ("rename 'a', 'b'", ["a", "b"]),
    ("copy('a', 'b')", ["a", "b"]),
    ("truncate('a', 0)", ["a"]),
])
def test_a_call_that_changes_a_file_names_it_or_every_text(text: str, expected: list[str]) -> None:
    assert other_scripts.written(text) == expected


@pytest.mark.parametrize("text", [
    "fs.readFileSync('a')",
    "File.read('a')",
    "File.open('a.c')",
    "File.open('a.c', 'r')",
    "open(F, '<', 'a.c')",
    "open(F, 'a.txt')",
    "s/copy/move/; print 'a'",
    "print 'a'",
])
def test_a_text_that_changes_no_file_names_none(text: str) -> None:
    assert not other_scripts.written(text)


@pytest.mark.parametrize(("command", "expected"), [
    ("node -e \"fs.rmSync('a')\"", [("a", COVERED)]),
    ("D=a; ruby -e \"File.delete('$D/b')\"", [("a/b", COVERED)]),
    ("perl <<'E'\nunlink 'a';\nE", [("a", COVERED)]),
    ("perl - < none.pl", []),
    ("node -e \"fs.rmSync('')\"", []),
    ("echo \"fs.rmSync('a')\"", []),
    ("> a", []),
])
def test_the_text_a_command_hands_to_its_program_is_searched(
    command: str, expected: list[tuple[str, str]]
) -> None:
    assert named(command) == expected
