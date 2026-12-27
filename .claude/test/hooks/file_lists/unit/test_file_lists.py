from collections.abc import Callable, Iterable, Sequence
from pathlib import Path

import pytest

import file_lists
import program_writes
import shell_reader
import shell_steps
from program_writes import COVERED, REMOVED, WRITTEN, Target
from shell_reader import Token
from shell_steps import Shell

Find = Callable[[Sequence[Token], Shell, file_lists.Destinations], Iterable[Target]]
READERS: dict[str, Find] = {"find": file_lists.acted_on, "xargs": file_lists.handed}


def inner(words: Sequence[Token], _: Shell) -> list[Target]:
    known = words[0] in program_writes.PROGRAMS
    return program_writes.targets(words[0], words[1:]) if known else []


def found(command: str, root: Path) -> list[Target]:
    tokens, _ = shell_reader.attempt(command)
    shell = Shell.first(tokens, root, root)
    return [
        target
        for at, _, readings in shell_steps.steps(shell, tokens)
        for words in readings
        if words and words[0] in READERS
        for target in READERS[words[0]](words[1:], at, inner)
    ]


def named(command: str, root: Path = Path("/work")) -> list[tuple[str, str]]:
    return [(target.path, target.kind) for target in found(command, root)]


@pytest.mark.parametrize(("command", "expected"), [
    ("find a b -delete", [("a", COVERED), ("b", COVERED)]),
    ("find -delete", [(".", COVERED)]),
    ("find -L a -type f -delete", [("a", COVERED)]),
    ("find a -exec rm {} \\;", [("a", COVERED)]),
    ("find a -exec rm {} +", [("a", COVERED)]),
    ("find a -exec touch b \\;", [("b", WRITTEN)]),
    ("find a -execdir touch {}.b \\;", [("$.b", WRITTEN)]),
    ("find a -exec cp {} b \\;", [("b", WRITTEN)]),
    ("find a -exec cat {} \\;", []),
    ("find a -name '*.c'", []),
])
def test_find_changes_the_files_it_finds(command: str, expected: list[tuple[str, str]]) -> None:
    assert named(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("find a -name '*.c' -delete", ("*.c",)),
    ("find a -iname '*.c' -o -name '*.h' -delete", ("*.c", "*.h")),
    ("find a ! -name '*.c' -delete", ()),
    ("find a -not -name '*.c' -delete", ()),
    ("find a -type f -delete", ()),
])
def test_find_changes_only_the_names_it_looks_for(command: str, expected: tuple[str, ...]) -> None:
    assert [target.only for target in found(command, Path("/work"))] == [expected]


@pytest.mark.parametrize(("command", "expected"), [
    ("find a | xargs rm", [("a", COVERED)]),
    ("ls a | xargs rm", [("a", COVERED)]),
    ("ls | xargs rm", [(".", COVERED)]),
    ("ls -1 a | xargs rm", [("a", COVERED)]),
    ("rg -l a | xargs rm", [("a", COVERED), (".", COVERED)]),
    ("echo a | xargs rm", [("a", COVERED)]),
    ("echo | xargs rm", []),
    ("ls a | grep b | xargs rm", [("a", COVERED), ("b", COVERED)]),
    ("sort a | xargs rm", []),
    ("ls a; echo b | xargs rm", [("b", COVERED)]),
    ("xargs rm <<'E'\na\n\nb\nE", [("a", WRITTEN), ("b", WRITTEN)]),
    ("xargs rm < none", []),
    ("echo a | xargs -n 1 -P 4 rm", [("a", COVERED)]),
    ("echo a | xargs -I{} touch b/{}", [("b/$", WRITTEN)]),
    ("echo a | xargs -I F touch F", [("a", COVERED)]),
    ("echo a | xargs -I{} cp {} b", [("b", WRITTEN)]),
    ("echo a | xargs -I{} cp c b", [("b", WRITTEN)]),
    ("echo a | xargs", []),
    ("echo a | xargs rm b", [("b", REMOVED), ("a", COVERED)]),
])
def test_xargs_changes_what_it_is_handed(command: str, expected: list[tuple[str, str]]) -> None:
    assert named(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("echo a | xargs -I{} cp {} b", ["a"]),
    ("echo a | xargs -I{} cp c b", ["c"]),
])
def test_what_is_copied_goes_with_its_folder(command: str, expected: list[str]) -> None:
    assert [target.sources for target in found(command, Path("/work"))] == [expected]


@pytest.mark.parametrize(("command", "expected"), [
    ("git ls-files a | xargs rm", ["a"]),
    ("git ls-files | xargs rm", ["."]),
    ("git diff --name-only | xargs rm", ["."]),
    ("git diff --name-only main -- a | xargs rm", ["a"]),
    ("git -C a diff --name-only | xargs rm", ["."]),
    ("git branch | xargs rm", []),
    ("git | xargs rm", []),
])
def test_xargs_changes_the_files_git_lists(
    command: str, expected: list[str], repository: Path
) -> None:
    (repository / "a").mkdir()
    paths = [path for path, _ in named(command, repository)]
    assert [str((repository / path).relative_to(repository)) for path in paths] == expected


def test_xargs_changes_the_files_a_file_lists(tmp_path: Path) -> None:
    (tmp_path / "list").write_text("a\nb\n")
    assert named("cat list none | xargs rm", tmp_path) == [("a", WRITTEN), ("b", WRITTEN)]
