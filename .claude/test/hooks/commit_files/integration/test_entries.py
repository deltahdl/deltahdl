from collections.abc import Callable
from pathlib import Path

import pytest

import commit_files

MAIN = "src/main.cpp"
SPARE = "src/spare.cpp"
NEW = "src/new.cpp"
NEAR = "src/a1.cpp"
PATTERN = "src/a[1].cpp"


@pytest.fixture(name="contents")
def fixture_contents(repository: Path) -> Callable[..., dict[str, str | None]]:
    def read(*taken: str) -> dict[str, str | None]:
        commit = commit_files.Commit([("HEAD", None)], set(taken), [], False)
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


@pytest.fixture(name="gained")
def fixture_gained(repository: Path) -> Callable[..., dict[str, set[int]]]:
    def read(*taken: str) -> dict[str, set[int]]:
        commit = commit_files.Commit([("HEAD", None)], set(taken), [], False)
        return {path: added for path, _, added, _ in commit_files.entries(repository, commit)}

    return read


@pytest.fixture()
def side_by_side(repository: Path, git: Callable[..., str]) -> None:
    for text in ("int a;\n", "int a;\nint b;\n"):
        (repository / PATTERN).write_text(text)
        (repository / NEAR).write_text(text * 2)
        git(repository, "add", "--all")
        if text == "int a;\n":
            git(repository, "commit", "--quiet", "--message", "Start them")


@pytest.mark.usefixtures("side_by_side")
@pytest.mark.parametrize("taken", [(), (PATTERN,), (NEAR, PATTERN)])
def test_a_name_that_reads_as_a_pattern_is_not_taken_for_another_file(
    gained: Callable[..., dict[str, set[int]]], taken: tuple[str, ...]
) -> None:
    assert gained(*taken) == {NEAR: {2, 4}, PATTERN: {2}}


def test_a_new_file_whose_name_reads_as_a_pattern_is_all_new(
    gained: Callable[..., dict[str, set[int]]], repository: Path, git: Callable[..., str]
) -> None:
    (repository / NEAR).write_text("int a;\n")
    git(repository, "add", "--all")
    git(repository, "commit", "--quiet", "--message", "Start it")
    (repository / PATTERN).write_text("int b;\n")
    assert gained(PATTERN) == {PATTERN: {1, 2}}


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
    gained: Callable[..., dict[str, set[int]]], taken: set[str], expected: dict[str, set[int]]
) -> None:
    assert gained(*taken) == expected
