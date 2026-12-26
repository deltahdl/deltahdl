from collections.abc import Callable
from pathlib import Path

import pytest

import commit_files

MAIN = "src/main.cpp"
SPARE = "src/spare.cpp"
NEW = "src/new.cpp"


@pytest.fixture(name="contents")
def fixture_contents(repository: Path) -> Callable[..., dict[str, str | None]]:
    def read(*taken: str) -> dict[str, str | None]:
        commit = commit_files.Commit("HEAD", set(taken), [], False)
        return {path: text for path, text, _, _ in commit_files.entries(repository, commit)}

    return read


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        (f"rm --quiet {SPARE}", {SPARE: None}),
        (f"rm --quiet --cached {SPARE}", {SPARE: None}),
        ("mv README.md src/read.txt", {"README.md": None, "src/read.txt": "A repository.\n"}),
        ("update-index --chmod=+x README.md", {"README.md": "A repository.\n"}),
        ("status", {}),
    ],
)
def test_every_staged_change_is_listed(
    contents: Callable[..., dict[str, str | None]],
    repository: Path,
    git: Callable[..., str],
    command: str,
    expected: dict[str, str | None],
) -> None:
    git(repository, *command.split())
    assert contents() == expected


def test_a_name_that_git_quotes_is_listed_as_it_is(
    contents: Callable[..., dict[str, str | None]], repository: Path, git: Callable[..., str]
) -> None:
    (repository / 'src/a"b.cpp').write_text("int a;\n")
    git(repository, "add", "--all")
    assert contents() == {'src/a"b.cpp': "int a;\n"}


def test_a_file_left_unmerged_is_not_listed(
    contents: Callable[..., dict[str, str | None]], repository: Path, git: Callable[..., str]
) -> None:
    for branch, text in (("other", "int a;\n"), ("another", "int b;\n")):
        git(repository, "switch", "--quiet", "--create", branch, "main")
        (repository / MAIN).write_text(text)
        git(repository, "commit", "--quiet", "--all", "--message", "Change it")
    git(repository, "read-tree", "-m", "main", "another", "other")
    assert contents() == {}


@pytest.fixture()
def rewritten(repository: Path, git: Callable[..., str]) -> None:
    text = (repository / MAIN).read_text()
    (repository / MAIN).write_text(f"{text}int a;\n")
    git(repository, "add", MAIN)
    (repository / MAIN).write_text(f"int b;\nint c;\n{text}")
    (repository / NEW).write_text("int d;\n")
    (repository / SPARE).unlink()


@pytest.mark.usefixtures("rewritten")
def test_a_staged_file_is_read_as_it_is_staged(
    contents: Callable[..., dict[str, str | None]]
) -> None:
    assert contents() == {MAIN: "int main() { return 0; }\nint a;\n"}


@pytest.mark.usefixtures("rewritten")
def test_a_file_the_commit_takes_in_is_read_as_it_stands(
    contents: Callable[..., dict[str, str | None]]
) -> None:
    assert contents(MAIN, NEW, SPARE, "src/none.cpp") == {
        MAIN: "int b;\nint c;\nint main() { return 0; }\n",
        NEW: "int d;\n",
        SPARE: None,
        "src/none.cpp": None,
    }


@pytest.mark.usefixtures("rewritten")
@pytest.mark.parametrize(
    ("taken", "expected"),
    [
        (set(), {MAIN: {2}}),
        ({MAIN, NEW, SPARE}, {MAIN: {1, 2}, NEW: {1, 2}, SPARE: set()}),
    ],
)
def test_the_lines_a_file_gains_are_listed(
    repository: Path, taken: set[str], expected: dict[str, set[int]]
) -> None:
    found = commit_files.entries(repository, commit_files.Commit("HEAD", taken, [], False))
    assert {path: added for path, _, added, _ in found} == expected
