from pathlib import Path

import pytest

import script_writes
import shell_reader
import shell_steps
from program_writes import COVERED, REMOVED, WRITTEN, Target
from script_writes import Script
from shell_steps import Shell
from source_reach import ANY

HEAD = "import os, shutil, fileinput, contextlib, subprocess, tarfile\nfrom pathlib import Path\n"


def read(text: str) -> Script:
    script = script_writes.read(HEAD + text, ["-", "a"], lambda name: f"<{name}>")
    assert script is not None
    return script


def given(command: str, *piped: str) -> list[Script | None]:
    tokens, _ = shell_reader.attempt(command)
    shell = Shell.first(tokens, Path("/work"), Path("/work"))
    return [
        script_writes.given(words, at, lambda _: piped)
        for at, _, readings in shell_steps.steps(shell, tokens)
        for words in readings
    ]


def paths(command: str) -> list[list[str] | None]:
    scripts = given(command)
    return [[target.path for target in each.targets] if each else None for each in scripts]


@pytest.mark.parametrize(("text", "expected"), [
    ("Path('a').write_text('')", [("a", WRITTEN)]),
    ("Path('a').write_bytes(b'')", [("a", WRITTEN)]),
    ("Path('a').touch()", [("a", WRITTEN)]),
    ("Path('a').unlink()", [("a", REMOVED)]),
    ("Path('a').rmdir()", [("a", REMOVED)]),
    ("Path('a').rename('b')", [("a", REMOVED), ("b", WRITTEN)]),
    ("Path('a').replace(target='b')", [("a", REMOVED), ("b", WRITTEN)]),
    ("Path('a').open('w')", [("a", WRITTEN)]),
    ("Path('a').open(mode='a')", [("a", WRITTEN)]),
    ("os.remove('a')", [("a", REMOVED)]),
    ("os.unlink(path='a')", [("a", REMOVED)]),
    ("os.truncate('a', 0)", [("a", WRITTEN)]),
    ("os.rename('a', 'b')", [("a", REMOVED), ("b", WRITTEN)]),
    ("os.replace(src='a', dst='b')", [("a", REMOVED), ("b", WRITTEN)]),
    ("shutil.rmtree('a')", [("a", COVERED)]),
    ("shutil.copy('a', 'b')", [("b", WRITTEN)]),
    ("shutil.move('a', 'b')", [("a", REMOVED), ("b", WRITTEN)]),
    ("shutil.copytree('a', 'b')", [("b", WRITTEN)]),
    ("for line in fileinput.input('a', inplace=True): pass", [("a", WRITTEN)]),
    ("for line in fileinput.input(['a', 'b'], inplace=x): pass", [("a", WRITTEN), ("b", WRITTEN)]),
    ("for line in fileinput.input(x, inplace=True): pass", [("$", WRITTEN)]),
    ("for line in fileinput.input(inplace=True): pass", [("-", WRITTEN), ("a", WRITTEN)]),
    ("tarfile.open('a', 'w:gz')", [("a", WRITTEN)]),
    ("tarfile.open('a').extractall('b')", [("b", WRITTEN)]),
    ("tarfile.open('a').extractall()", [(".", WRITTEN)]),
    ("os.chdir('d')\nos.remove('a')", [("a", REMOVED), ("d/a", REMOVED)]),
])
def test_each_call_that_changes_a_file_names_it(
    text: str, expected: list[tuple[str, str]]
) -> None:
    assert [(target.path, target.kind) for target in read(text).targets] == expected


@pytest.mark.parametrize("mode", ["w", "wt", "wb", "w+b", "wb+", "r+", "rb+", "r+b", "x", "a"])
def test_a_file_opened_with_a_mode_that_writes_is_written(mode: str) -> None:
    assert read(f"open('a', '{mode}')").targets == [Target("a")]


def test_a_file_opened_with_a_mode_that_is_not_known_is_written() -> None:
    assert read("open('a', x)").targets == [Target("a")]


@pytest.mark.parametrize("text", [
    "open('a')",
    "open('a', 'r')",
    "open('a', mode='rb')",
    "Path('a').open()",
    "Path('a').read_text()",
    "Image.open('a.png')",
    "x.open(y)",
    "'a'.replace('b', 'c')",
    "x.replace(tzinfo=y)",
    "x.rename()",
    "for line in fileinput.input('a'): pass",
    "for line in fileinput.input('a', inplace=False): pass",
    "print('a')",
    "x()()",
])
def test_a_call_that_changes_no_file_names_none(text: str) -> None:
    assert not read(text).targets


@pytest.mark.parametrize(("text", "expected"), [
    ("shutil.copy('a/b', 'c')", ["a/b"]),
    ("shutil.copytree('a', 'c')", ["a/"]),
    ("tarfile.open('a').extractall('c')", [ANY]),
])
def test_what_is_put_into_a_folder_goes_with_it(text: str, expected: list[str]) -> None:
    assert [list(target.sources) for target in read(text).targets] == [expected]


@pytest.mark.parametrize(("text", "expected"), [
    ("subprocess.run('rm a', shell=True)", ["rm a"]),
    ("subprocess.run(['rm', 'a b'])", ["rm 'a b'"]),
    ("subprocess.run(args=['rm', x])", ['rm "$"']),
    ("subprocess.run(['rm', 'a'], cwd='d')", ["cd d && rm a"]),
    ("subprocess.run(x)", ["$"]),
    ("os.system(command='rm a')", ["rm a"]),
    ("print('rm a')", []),
])
def test_a_command_a_script_runs_is_given_back(text: str, expected: list[str]) -> None:
    assert read(text).commands == expected


@pytest.mark.parametrize("text", ["open('a', 'w'", "print 'a'", "a\0"])
def test_a_text_that_is_not_python_is_not_read(text: str) -> None:
    assert script_writes.read(text, [], str) is None


@pytest.mark.parametrize(("command", "expected"), [
    ("python3 -c \"open('a', 'w')\"", [["a"]]),
    ("python3 -Ic \"open('a', 'w')\"", [["a"]]),
    ("python3 -I -W ignore -c \"open('a', 'w')\"", [["a"]]),
    ("/usr/bin/python3.14 -c \"open('a', 'w')\"", [["a"]]),
    ("F=a; python3 -c \"open('$F', 'w')\"", [None, ["a"]]),
    ("python3 -c \"import sys; open(sys.argv[1], 'w')\" a", [["a"]]),
    ("python3 -c", [[]]),
    ("python3 <<'E'\nopen('a', 'w')\nE", [["a"]]),
    ("python3 - a <<'E'\nimport sys\nopen(sys.argv[1], 'w')\nE", [["a"]]),
    ("F=a; python3 - <<E\nopen('$F', 'w')\nE", [None, ["a"]]),
    ("F=a; python3 - <<E\nopen('${F}', 'w')\nE", [None, ["a"]]),
    ("F=a; python3 - <<'E'\nopen('$F', 'w')\nE", [None, ["$F"]]),
    ("F=a; python3 - <<'E'\nimport os\nopen(os.environ['F'], 'w')\nE", [None, ["a"]]),
    ("python3 - <<< \"open('a', 'w')\"", [["a"]]),
    ("F=a; python3 - <<< \"open('$F', 'w')\"", [None, ["a"]]),
    ("python3 - <<E\nopen('a', 'w')\nprint('$(ls)')\nE", [None, ["a"]]),
    ("python3 - < none.py", [[]]),
    ("python3 - <<'E'\nopen('a', 'w'\nE", [[]]),
    ("python3 a.py", [None]),
    ("python3 -m a", [None]),
    ("python3 -W", [[]]),
    ("cat a", [None]),
    ("> a", [None]),
])
def test_the_text_a_command_hands_to_python_is_read(
    command: str, expected: list[list[str] | None]
) -> None:
    assert paths(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("python3", ["a"]),
    ("python3 - b", ["a"]),
    ("python3 -c 'print()'", []),
    ("python3 b.py", None),
])
def test_the_text_piped_into_python_is_read(command: str, expected: list[str] | None) -> None:
    script = given(command, "open('a', 'w')")[0]
    assert (script and [target.path for target in script.targets]) == expected
