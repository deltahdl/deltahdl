from collections.abc import Callable
from pathlib import Path

import pytest

import git_diffs

NAMES = (
    "src/a b.cpp",
    'src/a"b.cpp',
    "src/a\\b.cpp",
    "src/a\tb.cpp",
    "src/a\nb.cpp",
    "src/na\u00efve.cpp",
)


def test_what_each_file_gains_is_read_from_what_git_prints(
    repository: Path, git: Callable[..., str], push: Callable[[dict[str, str]], str]
) -> None:
    push({"src/old.cpp": "int a;\n"})
    push({**dict.fromkeys(NAMES, "int b;\n"), "src/old.cpp": "int a;\nint c;\n"})
    added, _ = git_diffs.added_lines(git(repository, "diff", "-U0", "HEAD~1", "HEAD"))
    assert added == {**{name: {1} for name in NAMES}, "src/old.cpp": {2}}


@pytest.mark.parametrize("name", NAMES)
def test_a_file_is_followed_to_the_name_git_gives_it(
    repository: Path, git: Callable[..., str], push: Callable[[dict[str, str]], str], name: str
) -> None:
    push({"src/old.cpp": "int a;\nint b;\nint c;\n"})
    (repository / "src/old.cpp").rename(repository / name)
    push({})
    listing = git(repository, "diff", "-z", "--name-status", "--find-renames", "HEAD~1", "HEAD")
    assert git_diffs.moved_path("src/old.cpp", listing) == name
