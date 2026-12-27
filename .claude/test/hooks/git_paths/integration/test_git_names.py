from pathlib import Path

import pytest

import commit_files
import written_files

ROOT = Path("/work/repository")
AWAY = "../../tmp"
ALL = ["src", "lib/cpp", "test/src"]
S = "src/main.cpp"
WHERE = f"--git-dir={ROOT}/.git --work-tree={ROOT}"


def written(command: str, folder: str = ".") -> list[str]:
    return written_files.written_scope_paths(command, ROOT / folder, ROOT)


@pytest.mark.parametrize("folder", [".", "docs", "src"])
@pytest.mark.parametrize(
    "command",
    [
        "git restore :/",
        "git restore ':(top)'",
        "git checkout -- :/",
        "git checkout HEAD~5 -- :/",
        "git rm -rf :/",
        "git restore ':(top)*.cpp'",
        "git restore ':!README.md'",
        "git restore ':^README.md'",
        "git restore ':(exclude)README.md'",
        "git checkout -- ':!README.md'",
        "git checkout HEAD ':!README.md'",
        "D=':/'; git restore $D",
    ],
)
def test_the_top_and_what_only_leaves_something_out_reach_the_source_folders(
    command: str, folder: str
) -> None:
    assert set(ALL) <= set(written(command, folder))


@pytest.mark.parametrize(
    ("command", "folder", "expected"),
    [
        ("git restore :", ".", ALL),
        ("git restore :", "src", ["src"]),
        ("git restore ':/src'", "docs", ["src"]),
        (f"git restore ':/{S}'", "docs", [S]),
        ("git restore ':(top)src/main.cpp'", "docs", [S]),
        ("git restore ':(top,glob)src/*.cpp'", "docs", ["src/*.cpp"]),
        ("git restore ':(icase)SRC'", ".", ["src"]),
        ("git --icase-pathspecs restore SRC", ".", ["src"]),
        ("GIT_ICASE_PATHSPECS=1 git restore SRC", ".", ["src"]),
        ("git restore ':(glob)**/main.cpp'", ".", ALL),
        ("git restore ':(glob)*/main.cpp'", ".", [S]),
        ("git restore ':(attr:x)'", ".", ALL),
        ("git restore ':(attr:x)src'", ".", ["src"]),
        ("git restore {src/*.cpp,docs}", ".", ["src"]),
        ("git restore 'src?main.cpp'", ".", ["src"]),
    ],
)
def test_the_notation_of_git_names_source_files(
    command: str, folder: str, expected: list[str]
) -> None:
    assert written(command, folder) == expected


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        (f"git {WHERE} restore {S}", [S]),
        (f"git {WHERE} restore .", ALL),
        (f"git {WHERE} restore :/src", ["src"]),
        (f"git {WHERE} rm {S}", [S]),
        (f"git {WHERE} mv {S} b", [S]),
        (f"git {WHERE} update-index {S}", [S]),
        (f"GIT_DIR={ROOT}/.git GIT_WORK_TREE={ROOT} git restore {S}", [S]),
        (f"export GIT_WORK_TREE={ROOT}; git restore {S}", [S]),
        (f"env GIT_WORK_TREE={ROOT} git restore {S}", [S]),
        (f"R={ROOT}; git --work-tree=$R restore {S}", [S]),
        (f"git -C /work --work-tree=repository restore {S}", [S]),
    ],
)
def test_a_work_tree_named_from_outside_is_where_the_files_are(
    command: str, expected: list[str]
) -> None:
    assert written(command, AWAY) == expected


@pytest.mark.parametrize(
    ("command", "end"),
    [
        (f"git --work-tree=$R restore {S}", commit_files.UNNAMED),
        (f"git -C {ROOT} restore :/$D", commit_files.UNNAMED),
        ("git -C $R restore :/", commit_files.UNNAMED),
        ("cd $R && git restore :/", commit_files.UNRESOLVED),
    ],
)
def test_a_place_that_is_not_known_may_be_the_repository(command: str, end: str) -> None:
    assert [path.endswith(end) for path in written(command, AWAY)] == [True]


@pytest.mark.parametrize(
    ("command", "folder"),
    [
        ("git restore :/README.md", "src"),
        ("git restore ':(top)scripts'", "src"),
        ("git restore :", "docs"),
        ("git restore . ':!x'", "docs"),
        ("git restore ':(attr:x)'", "docs"),
        ("git restore ':(glob)*.cpp'", "."),
        ("git restore ':(literal)*'", "."),
        ("git restore ':(icase)DOCS'", "."),
        ("git restore SRC", "."),
        ("git restore --staged :/", "."),
        ("git restore ''", "."),
        ("git restore :/", AWAY),
        (f"git --work-tree=/tmp/y restore {S}", "."),
        (f"git {WHERE} restore .", "docs"),
        ("D=docs; git restore :/$D", "src"),
        ("git diff ':!src'", "."),
    ],
)
def test_the_notation_goes_through_where_it_names_no_source_file(
    command: str, folder: str
) -> None:
    assert written(command, folder) == []
