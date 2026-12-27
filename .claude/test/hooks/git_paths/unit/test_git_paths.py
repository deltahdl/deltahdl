from pathlib import Path

import pytest

import git_paths
import shell_reader
from git_paths import Place, Spec
from shell_reader import Token
from shell_steps import Shell
from source_reach import ANY

ROOT = Path("/work/repository")
DOCS = ROOT / "docs"
AWAY = Path("/tmp/x")
STORE = "/work/repository/.git"
OF_GIT = ("-c", "--attr-source", "--config-env", "--git-dir", "--namespace", "--work-tree")


def tokens(text: str) -> list[Token]:
    return [Token(word) for word in text.split()]


def started(command: str, cwd: Path, root: Path = ROOT) -> tuple[Shell, list[Token]]:
    words, _ = shell_reader.attempt(command)
    shell = Shell.first(words, cwd, root)
    shell.step(words, [], False)
    return shell, words[[str(word) for word in words].index("git") + 1:]


@pytest.mark.parametrize(
    ("words", "expected"),
    [
        ("commit -a", ({}, ["commit", "-a"])),
        ("-C src commit -C HEAD", ({"-C": ["src"]}, ["commit", "-C", "HEAD"])),
        (
            "-C src --no-pager -C ../lib add .",
            ({"-C": ["src", "../lib"], "--no-pager": [""]}, ["add", "."]),
        ),
        ("--git-dir=x commit", ({"--git-dir": ["x"]}, ["commit"])),
        *((f"{option} commit add .", ({option: ["commit"]}, ["add", "."])) for option in OF_GIT),
        ("--version", ({"--version": [""]}, [])),
        ("-C", ({"-C": [""]}, [])),
        ("", ({}, [])),
    ],
)
def test_the_options_of_git_are_told_from_its_command(
    words: str, expected: tuple[dict[str, list[str]], list[str]]
) -> None:
    assert git_paths.parts(tokens(words)) == expected


@pytest.mark.parametrize(
    ("command", "cwd", "expected"),
    [
        ("git x", ROOT, Place(ROOT, ROOT, ROOT, ROOT)),
        ("git x", DOCS, Place(DOCS, DOCS, ROOT, DOCS)),
        ("git x", AWAY, Place(AWAY, AWAY, AWAY, AWAY)),
        ("git -C docs -C .. x", ROOT, Place(ROOT, ROOT, ROOT, ROOT)),
        ("git -C $D x", ROOT, Place(None, None, None, None)),
        ("D=docs; git -C $D/.. x", ROOT, Place(ROOT, ROOT, ROOT, ROOT)),
        (f"git --work-tree={ROOT} x", AWAY, Place(AWAY, ROOT, ROOT, AWAY)),
        (f"git --work-tree {ROOT} x", AWAY, Place(AWAY, ROOT, ROOT, AWAY)),
        (f"GIT_WORK_TREE={ROOT} git x", AWAY, Place(AWAY, ROOT, ROOT, AWAY)),
        (f"git --work-tree={ROOT} -C {ROOT}/docs x", AWAY, Place(DOCS, DOCS, ROOT, DOCS)),
        ("git --work-tree= x", ROOT, Place(ROOT, ROOT, ROOT, ROOT)),
        ("GIT_WORK_TREE= git x", ROOT, Place(ROOT, ROOT, ROOT, ROOT)),
        ("git --work-tree=$D x", ROOT, Place(ROOT, None, None, ROOT)),
        (f"git -C $D --work-tree={ROOT} x", AWAY, Place(None, ROOT, ROOT, None)),
        (f"git --git-dir={STORE} x", AWAY, Place(AWAY, AWAY, AWAY, ROOT)),
        (f"GIT_DIR={STORE} git x", AWAY, Place(AWAY, AWAY, AWAY, ROOT)),
        ("git --git-dir=../.git x", DOCS, Place(DOCS, DOCS, DOCS, ROOT)),
        ("git --git-dir=$D x", ROOT, Place(ROOT, ROOT, ROOT, None)),
    ],
)
def test_the_folders_git_works_in_are_known(command: str, cwd: Path, expected: Place) -> None:
    shell, words = started(command, cwd)
    assert git_paths.places(shell, git_paths.parts(words)[0]) == [expected]


@pytest.mark.parametrize(
    ("folder", "expected"), [("a/b", "a"), ("a", "a"), ("b", "."), ("..", "..")]
)
def test_the_top_is_the_nearest_folder_that_holds_a_repository(
    tmp_path: Path, folder: str, expected: str
) -> None:
    root = tmp_path / "root"
    (root / "a/.git").mkdir(parents=True)
    start = (root / folder).resolve()
    assert git_paths.top_of(start, root) == (root / expected).resolve()


@pytest.mark.parametrize(
    ("text", "path", "magic"),
    [
        ("a", "a", set()),
        ("", "", set()),
        (":", ".", set()),
        (":a", "a", set()),
        (":/", ".", {"top"}),
        (":/a", "a", {"top"}),
        (":/:a", "a", {"top"}),
        (":!a", "a", {"exclude"}),
        (":^a", "a", {"exclude"}),
        (":/!a", "a", {"top", "exclude"}),
        (":(top)", ".", {"top"}),
        (":(top)a", "a", {"top"}),
        (":(top,glob)a", "a", {"top", "glob"}),
        (":(attr:x)", ".", {"attr"}),
        (":(exclude,attr:x)a", "a", {"exclude", "attr"}),
    ],
)
def test_the_notation_before_a_path_is_read(text: str, path: str, magic: set[str]) -> None:
    assert git_paths.spec(text) == Spec(path, frozenset(magic))


@pytest.mark.parametrize(
    ("path", "magic", "expected"),
    [
        ("a", "", ["a"]),
        ("a/*.cpp", "", [f"a/{ANY}"]),
        ("a?b", "", [f"a{ANY}"]),
        ("a[bc]", "", [f"a{ANY}"]),
        ("{a/*,b}", "", [f"a/{ANY}", "b"]),
        ("a/*.cpp", "glob", ["a/*.cpp"]),
        ("a/**/b", "glob", [f"a/{ANY}"]),
        ("a/*", "literal", ["a/[*]"]),
    ],
)
def test_a_pattern_of_git_reaches_past_a_folder_unless_told_not_to(
    path: str, magic: str, expected: list[str]
) -> None:
    assert Spec(path, frozenset({magic})).patterns() == expected


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("restore :!a", True),
        ("restore :!a :^b", True),
        ("restore . :!a", False),
        ("restore", False),
        ("restore -s HEAD :!a", True),
        ("rm -r :!a", True),
        ("checkout -- :!a", True),
        ("checkout HEAD -- :!a", True),
        ("checkout HEAD -- a :!a", False),
        ("checkout HEAD :!a", True),
        ("checkout :!a", True),
        ("checkout HEAD a :!a", False),
        ("checkout HEAD --", False),
        ("restore $D", False),
    ],
)
def test_paths_that_only_leave_something_out_are_told(command: str, expected: bool) -> None:
    shell, (name, *after) = started(f"git {command}", ROOT)
    assert git_paths.only_leaves_out(name, after, shell) is expected


def test_a_command_may_touch_the_folder_it_starts_in_its_files_and_its_repository() -> None:
    assert Place(AWAY, DOCS, ROOT, None).folders() == {AWAY, DOCS, None}
