import subprocess
from collections.abc import Callable
from pathlib import Path

import pytest

import written_files

MAIN = "src/main.cpp"
ODD = ("src/with space.cpp", 'src/a"b.cpp', "src/a\tb.cpp", "src/na\u00efve.cpp")


@pytest.fixture(name="changed")
def fixture_changed(repository: Path) -> Callable[[str, str], list[str]]:
    def read(command: str, patch: str) -> list[str]:
        (repository / "change.patch").write_text(patch)
        return written_files.written_scope_paths(command, repository, repository)

    return read


@pytest.mark.parametrize("name", [MAIN, *ODD])
@pytest.mark.parametrize("text", ["int a;\n", "", "\0"])
def test_a_patch_git_made_is_read_for_the_file_it_changes(
    changed: Callable[[str, str], list[str]],
    repository: Path,
    git: Callable[..., str],
    name: str,
    text: str,
) -> None:
    (repository / name).write_text(text)
    git(repository, "add", "--all")
    patch = git(repository, "diff", "--cached", "--binary")
    assert changed("git apply change.patch", patch) == [name]


@pytest.mark.parametrize("name", ODD)
def test_a_patch_that_moves_a_file_is_read_for_both_its_names(
    changed: Callable[[str, str], list[str]], repository: Path, git: Callable[..., str], name: str
) -> None:
    git(repository, "mv", MAIN, name)
    patch = git(repository, "diff", "--cached", "--find-renames")
    assert set(changed("git apply change.patch", patch)) == {MAIN, name}


@pytest.mark.parametrize("name", [MAIN, *ODD])
def test_a_patch_that_changes_a_mode_is_read_for_its_file(
    changed: Callable[[str, str], list[str]], repository: Path, git: Callable[..., str], name: str
) -> None:
    git(repository, "mv", "--force", "src/spare.cpp", name)
    git(repository, "commit", "--quiet", "--message", "Move it")
    git(repository, "update-index", "--chmod=+x", name)
    assert changed("git apply change.patch", git(repository, "diff", "--cached")) == [name]


@pytest.mark.parametrize("name", [MAIN, ODD[0]])
@pytest.mark.parametrize("form", ["-u", "-c"])
def test_a_patch_diff_made_is_read_for_the_file_it_changes(
    changed: Callable[[str, str], list[str]], repository: Path, name: str, form: str
) -> None:
    (repository / name).write_text("int a;\n")
    (repository / "new.txt").write_text("int b;\n")
    made = subprocess.run(
        ["diff", form, name, "new.txt"], cwd=repository, capture_output=True, text=True, check=False
    )
    assert changed("patch -p0 < change.patch", made.stdout) == [name]


@pytest.mark.parametrize(("options", "expected"), [("-h", []), ("--exclude -h", [MAIN])])
def test_a_patch_is_applied_unless_help_is_asked_for_in_front(
    changed: Callable[[str, str], list[str]], repository: Path, options: str, expected: list[str]
) -> None:
    source = repository / MAIN
    before, command = source.read_text(), f"git apply {options} change.patch"
    named = changed(command, f"--- a/{MAIN}\n+++ b/{MAIN}\n@@ -1 +1 @@\n-{before}+int a;\n")
    subprocess.run(command.split(), cwd=repository, capture_output=True, check=False)
    applied = [] if source.read_text() == before else [MAIN]
    assert (named, applied) == (expected, expected)
