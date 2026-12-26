from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import mechanical
import rules

BUILD = "src/CMakeLists.txt"


def changes(root: Path, *bases: str) -> list[tuple[str, str, str]]:
    return [
        (path, base, state)
        for base in bases
        for path, state in rules.git_states(root, "--cached", base).items()
    ]


@pytest.fixture(name="staged")
def fixture_staged(
    repository: Path, git: Callable[..., str]
) -> Callable[[dict[str, str | None]], list[str]]:
    def run(files: dict[str, str | None]) -> list[str]:
        for name, text in files.items():
            if text is None:
                (repository / name).unlink()
            else:
                (repository / name).write_text(text)
        git(repository, "add", "--all")
        return mechanical.staged_problems(repository, changes(repository, "HEAD"))

    return run


@pytest.mark.parametrize("files", [
    {},
    {"README.md": "Changed.\n"},
    {"src/main.cpp": "#include <vector>\nint main() { return 0; }\n"},
    {"src/spare.cpp": "\n"},
    {"src/spare.cpp": None, BUILD: "add_library(deltahdl\n  main.cpp\n)\n"},
])
def test_a_mechanical_commit_is_explained(
    staged: Callable[[dict[str, str | None]], list[str]], files: dict[str, Any]
) -> None:
    assert staged(files) == []


@pytest.mark.parametrize(
    ("files", "expected"),
    [
        ({"src/main.cpp": "int main() { return 1; }\n"}, "src/main.cpp:1: changes 0 into 1"),
        (
            {"src/new.cpp": "int a;\n"},
            "src/new.cpp: the commit adds the file, which is not a mechanical change",
        ),
        (
            {"src/notes.txt": "a\n"},
            "src/notes.txt: the commit adds the file, which is not a mechanical change",
        ),
        (
            {"src/na\u00efve.cpp": "int a;\n"},
            "src/na\u00efve.cpp: the commit adds the file, which is not a mechanical change",
        ),
        (
            {'src/a"b.cpp': "int a;\n"},
            'src/a"b.cpp: the commit adds the file, which is not a mechanical change',
        ),
        (
            {"src/spare.cpp": None},
            "src/spare.cpp: the commit deletes the file, but a file it keeps still names spare.cpp",
        ),
        (
            {BUILD: None},
            "src/CMakeLists.txt: the commit deletes the file, which is not a mechanical change",
        ),
        (
            {BUILD: "add_library(deltahdl\n  main.cpp\n)\n"},
            (
                "src/CMakeLists.txt:3: removes 'spare.cpp', which names more than files the commit"
                " deletes"
            ),
        ),
        (
            {"test/src/unit/test_main.cpp": "int Spare;\n", "src/spare.cpp": "\n"},
            "src/spare.cpp:1: removes Spare, whose name still occurs elsewhere",
        ),
    ],
)
def test_any_other_commit_is_named(
    staged: Callable[[dict[str, str | None]], list[str]], files: dict[str, Any], expected: str
) -> None:
    assert expected in "\n".join(staged(files))


def test_a_file_that_becomes_a_program_is_named(
    staged: Callable[[dict[str, str | None]], list[str]], repository: Path
) -> None:
    (repository / "src/spare.cpp").unlink()
    (repository / "src/spare.cpp").symlink_to("main.cpp")
    assert staged({}) == [
        "src/spare.cpp: the commit changes the mode or type of the file, which is not a mechanical"
        " change"
    ]


def test_a_source_file_of_another_kind_is_named(
    staged: Callable[[dict[str, str | None]], list[str]], repository: Path, git: Callable[..., str]
) -> None:
    staged({"src/notes.txt": "a\n"})
    git(repository, "commit", "--quiet", "--message", "Add notes")
    assert staged({"src/notes.txt": "b\n"}) == [
        "src/notes.txt: only C++ sources and headers can change mechanically"
    ]


@pytest.mark.parametrize(
    ("files", "expected"),
    [
        ({"src/main.cpp": "#include <vector>\nint main() { return 0; }\n"}, []),
        ({"src/spare.cpp": None, BUILD: "add_library(deltahdl\n  main.cpp\n)\n"}, []),
        ({"src/main.cpp": "int main() { return 1; }\n"}, ["src/main.cpp:1: changes 0 into 1"]),
        (
            {BUILD: "add_library(deltahdl\n  main.cpp\n)\n"},
            [
                "src/CMakeLists.txt:3: removes 'spare.cpp', which names more than files the commit"
                " deletes"
            ],
        ),
    ],
)
def test_an_amended_commit_is_held_with_all_that_it_replaces(
    staged: Callable[[dict[str, str | None]], list[str]],
    repository: Path,
    git: Callable[..., str],
    files: dict[str, str | None],
    expected: list[str],
) -> None:
    staged(files)
    git(repository, "commit", "--quiet", "--message", "Change it")
    assert mechanical.staged_problems(repository, changes(repository, "HEAD~1")) == expected


def test_a_file_is_held_to_each_text_it_is_compared_with(
    staged: Callable[[dict[str, str | None]], list[str]], repository: Path, git: Callable[..., str]
) -> None:
    staged({"src/main.cpp": "int main() { return 1; }\n"})
    git(repository, "commit", "--quiet", "--message", "Change it")
    staged({"src/main.cpp": "#include <vector>\nint main() { return 1; }\n"})
    found = mechanical.staged_problems(repository, changes(repository, "HEAD", "HEAD~1"))
    assert found == ["src/main.cpp:1: changes 0 into 1"]


@pytest.mark.parametrize(
    ("new", "expected"),
    [
        ("int  a;\n", (0, [])),
        ("int b;\n", (1, ["renames a to b outside any function, so it is not a local name"])),
    ],
)
def test_two_files_can_be_compared_by_hand(
    exit_code: Callable[..., Any],
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    new: str,
    expected: tuple[int, list[str]],
) -> None:
    (tmp_path / "old.cpp").write_text("int a;\n")
    (tmp_path / "new.cpp").write_text(new)
    code = exit_code("mechanical.py", str(tmp_path / "old.cpp"), str(tmp_path / "new.cpp"))
    assert (
        code,
        [line.split(": ")[1] for line in capsys.readouterr().out.splitlines()],
    ) == expected


def test_comparing_by_hand_needs_two_files(exit_code: Callable[..., Any]) -> None:
    assert exit_code("mechanical.py", "old.cpp") == 2
