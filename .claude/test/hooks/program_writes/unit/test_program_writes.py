from collections.abc import Sequence

import pytest

import program_writes
from program_writes import COVERED, REMOVED, WRITTEN, Target
from shell_reader import Token
from source_reach import ANY


def found(command: str) -> list[tuple[str, str, Sequence[str]]]:
    name, *words = command.split()
    targets = program_writes.targets(name, [Token(word) for word in words])
    return [(target.path, target.kind, list(target.sources)) for target in targets]


@pytest.mark.parametrize(("command", "expected"), [
    ("tee -a a b", [("a", WRITTEN, []), ("b", WRITTEN, [])]),
    ("unlink a", [("a", WRITTEN, [])]),
    ("rm -rf a b", [("a", REMOVED, []), ("b", REMOVED, [])]),
    ("cp", []),
    ("cp a", []),
    ("cp a b", [("b", WRITTEN, ["a"])]),
    ("cp -r a/ b c", [("c", WRITTEN, ["a/", "b"])]),
    ("cp -t c a b", [("c", WRITTEN, ["a", "b"])]),
    ("mv", []),
    ("mv a", []),
    ("mv a/ b", [("a/", REMOVED, []), ("b", WRITTEN, ["a"])]),
    ("mv -t c a", [("a", REMOVED, []), ("c", WRITTEN, ["a"])]),
])
def test_each_program_names_what_it_writes_removes_and_puts_there(
    command: str, expected: list[tuple[str, str, Sequence[str]]]
) -> None:
    assert found(command) == expected


@pytest.mark.parametrize(("source", "expected"), [
    ("a", ["to/a"]),
    ("/x/a", ["to/a"]),
    ("a/", [f"to/{ANY}"]),
    ("a/.", [f"to/{ANY}"]),
    ("..", [f"to/{ANY}"]),
    ("a/*", ["to/*"]),
    ("a/{b,c}", ["to/b", "to/c"]),
    ("{a/b,c}", ["to/b", "to/c"]),
    ("", []),
])
def test_a_source_lands_under_its_own_last_name(source: str, expected: list[str]) -> None:
    assert program_writes.landed("to", [source]) == expected


@pytest.mark.parametrize(("kind", "text", "expected"), [
    (COVERED, ".", True),
    (COVERED, "a", True),
    (REMOVED, "a", True),
    (REMOVED, "a/", True),
    (REMOVED, ".", False),
    (REMOVED, "a/..", False),
    (REMOVED, "../", False),
    (WRITTEN, "a", False),
])
def test_what_a_target_takes_with_it(kind: str, text: str, expected: bool) -> None:
    assert Target("$D", kind).whole(text) is expected
