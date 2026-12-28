from pathlib import Path

import pytest

import script_files
import shell_reader
import shell_steps
from script_files import ScriptFile
from shell_steps import Files, Shell


def found(command: str, root: Path, opened: tuple[str, ...] = ()) -> list[ScriptFile]:
    tokens, _ = shell_reader.attempt(command)
    shell = Shell.first(tokens, root, root)
    shell.command = shell_steps.Running(
        set(), files=Files(opened=frozenset(root / each for each in opened))
    )
    scripts = []
    for at, targets, readings in shell_steps.steps(shell, tokens):
        script_files.keep(targets, readings, at)
        scripts += [script for words in readings for script in script_files.given(words, at)]
    return scripts


def programs(command: str, root: Path) -> list[tuple[str, str]]:
    return [(script.program, script.text) for script in found(command, root)]


@pytest.mark.parametrize(("command", "program"), [
    ("python3 a", "python3"),
    ("/usr/bin/python3.14 a", "python3.14"),
    ("python3 -I -W ignore a", "python3"),
    ("bash a", "bash"),
    ("bash -x -o pipefail a", "bash"),
    (". a", "."),
    ("source a", "source"),
    ("perl a", "perl"),
    ("ruby -I lib a", "ruby"),
    ("node a", "node"),
    ("./a", "sh"),
    ("cd . && ./a", "sh"),
    ("S=a; bash $S", "bash"),
])
def test_the_script_a_program_is_given_is_opened(
    command: str, program: str, tmp_path: Path
) -> None:
    (tmp_path / "a").write_text("text")
    assert programs(command, tmp_path) == [(program, "text")]


@pytest.mark.parametrize("command", [
    "for s in a; do bash $s; done",
    "for s in ./a; do bash \"$s\"; done",
    "for s in none a; do bash $s; done",
    "for s in bash; do $s a; done",
    "for s in bash; do for f in a; do $s $f; done; done",
    "s=none; s=a; bash $s",
    "for s in a; do cd . && bash $s; done",
    "for s in .; do bash $s/a; done",
    "for s in .; do (cd $s && bash a); done",
])
def test_a_script_is_opened_for_each_value_its_command_can_have(
    command: str, tmp_path: Path
) -> None:
    (tmp_path / "a").write_text("text")
    assert programs(command, tmp_path) == [("bash", "text")]


def test_a_script_is_given_each_value_of_a_loop_as_its_argument(tmp_path: Path) -> None:
    (tmp_path / "a").write_text("text")
    scripts = found("for each in b c; do bash a $each; done", tmp_path)
    assert [list(script.args) for script in scripts] == [["${each}"], ["b"], ["c"]]


@pytest.mark.parametrize(("line", "program"), [
    ("#!/bin/bash", "bash"),
    ("#! /bin/sh -e", "sh"),
    ("#!/usr/bin/env python3", "python3"),
    ("#!/usr/bin/env -S python3 -I", "python3"),
])
def test_the_first_line_of_a_script_names_its_program(
    line: str, program: str, tmp_path: Path
) -> None:
    (tmp_path / "a").write_text(line)
    assert programs("./a", tmp_path) == [(program, line)]


@pytest.mark.parametrize("command", [
    "python3 -c 'print()' a",
    "python3 -m a",
    "python3 - a",
    "python3",
    "bash -c a",
    "bash -s a",
    "perl -ne print a",
    "cat a",
    "a",
    "bash none",
    "bash $1",
    "for s in $(ls); do bash $s; done",
    "for s in b c; do bash $s; done",
    "cd $1 && bash a",
    "./other",
    "./binary",
    "> a",
])
def test_no_script_is_opened_where_none_is_run(command: str, tmp_path: Path) -> None:
    (tmp_path / "a").write_text("text")
    (tmp_path / "other").write_text("#!/usr/bin/awk -f\n")
    (tmp_path / "binary").write_bytes(b"\xcf\xfa\0\0")
    assert not found(command, tmp_path)


@pytest.mark.parametrize("folder", [".claude/hooks", ".claude/scripts", "scripts/tool"])
def test_a_script_of_the_repository_is_not_opened(folder: str, tmp_path: Path) -> None:
    (tmp_path / folder).mkdir(parents=True)
    (tmp_path / folder / "a.py").write_text("text")
    assert not found(f"python3 {folder}/a.py", tmp_path)


def test_a_script_is_not_opened_again_inside_itself(tmp_path: Path) -> None:
    (tmp_path / "a").write_text("text")
    assert not found("bash a", tmp_path, ("a",))


def test_the_words_behind_a_script_are_its_arguments(tmp_path: Path) -> None:
    (tmp_path / "a").write_text("text")
    assert [list(script.args) for script in found("bash -x a b -c", tmp_path)] == [["b", "-c"]]


@pytest.mark.parametrize(("command", "expected"), [
    ("cat > a <<'E'\nb\nE\nbash a", ["b\n"]),
    ("D=b; cat > a <<E\n$D\nE\nbash a", ["b\n"]),
    ("cat <<'E' > a\nb\nE\ncat >> a <<'E'\nc\nE\nbash a", ["b\n", "c\n"]),
    ("echo b > a; bash a", ["b"]),
    ("printf 'b\\nc' > a; bash a", ["b\nc"]),
    ("tee a <<'E'\nb\nE\nbash a", ["b\n"]),
    ("tee -a a <<'E' > c\nb\nE\nbash a", ["b\n"]),
    ("sort b > a; bash a", []),
    ("> a; bash a", []),
    ("cat > $1 <<'E'\nb\nE\nbash a", []),
])
def test_a_script_the_command_writes_first_is_read(
    command: str, expected: list[str], tmp_path: Path
) -> None:
    assert [script.text for script in found(command, tmp_path)] == expected


@pytest.mark.parametrize("command", [
    "bash <(cat a)",
    "bash -x <(cat a)",
    "bash <(echo text)",
    "bash <(cat < <(cat a))",
    "bash <(cat a | tee b)",
    "cat a > b; bash b",
    "cat none a > b; bash b",
    "cat a | tee b; bash b",
    "echo \"$(cat a)\" > b; bash b",
    "cat a > b; cat b > c; bash c",
    "cat a > b; cat b > c; cat c > b; bash b",
])
def test_a_script_that_other_commands_print_is_read(command: str, tmp_path: Path) -> None:
    (tmp_path / "a").write_text("text")
    assert ("bash", "text") in programs(command, tmp_path)


@pytest.mark.parametrize(("text", "expected"), [
    ("ls \"$@\"", ["ls \"$@\"", "ls b c"]),
    ("ls $*", ["ls $*", "ls b c"]),
    ("for f; do ls $f; done", ["for f; do ls $f; done", "for f in b c; do ls $f; done"]),
    ("shift; ls $1", ["shift; ls $1", "shift; ls b", "shift; ls c"]),
    ("ls $1", ["ls $1"]),
])
def test_a_script_that_takes_every_word_is_read_with_them_as_well(
    text: str, expected: list[str], tmp_path: Path
) -> None:
    (tmp_path / "a").write_text(text)
    assert [script.text for script in found("bash a b c", tmp_path)] == expected


@pytest.mark.parametrize("program", ["perl", "python3"])
def test_no_words_are_put_into_a_script_of_another_language(program: str, tmp_path: Path) -> None:
    (tmp_path / "a").write_text("shift; $1")
    assert programs(f"{program} a b", tmp_path) == [(program, "shift; $1")]


@pytest.mark.parametrize("command", [
    "cp a b; bash b",
    "mv a b; bash b",
    "install a b; bash b",
    "ln -s ../a c/b; bash c/b",
    "cp a c; bash c/a",
    "cp -r . ../c; bash ../c/a",
    "cp a b; cp b c; cp c b; bash b",
    "s=a; cp $s b; bash b",
    "cp a b; bash <(cat < b)",
    "cp a b; bash <(cat b)",
])
def test_a_script_that_is_copied_first_is_read_where_it_came_from(
    command: str, tmp_path: Path
) -> None:
    (tmp_path / "a").write_text("text")
    assert programs(command, tmp_path) == [("bash", "text")]


def test_the_words_behind_a_script_that_is_printed_are_its_arguments(tmp_path: Path) -> None:
    (tmp_path / "a").write_text("text")
    assert [list(script.args) for script in found("c=d; bash <(cat a) b $c", tmp_path)] == [
        ["b", "d"]
    ]


def test_a_script_of_the_repository_is_not_opened_where_it_is_printed(tmp_path: Path) -> None:
    (tmp_path / "scripts").mkdir()
    (tmp_path / "scripts/a").write_text("text")
    assert not found("bash <(cat scripts/a)", tmp_path)


def test_a_script_on_the_disk_and_what_the_command_writes_there_are_both_read(
    tmp_path: Path,
) -> None:
    (tmp_path / "a").write_text("old")
    assert [script.text for script in found("echo new > a; bash a", tmp_path)] == ["new", "old"]


@pytest.mark.parametrize("command", [
    "cat a", "cat a | grep b", "cat a > b", "cat a | tee b", "echo \"$(cat a)\"",
    "echo \"$(cat a)\" > b; bash c", "diff <(cat a) b", "cp a b", "cp a b; cat b", "wc < a",
])
def test_a_file_that_is_shown_is_opened_only_for_a_shell(
    command: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    opened: list[Path] = []

    def note(path: Path) -> list[str]:
        opened.append(path)
        return []

    monkeypatch.setattr(script_files, "on_disk", note)
    assert (found(command, tmp_path), tmp_path / "a" in opened) == ([], False)
