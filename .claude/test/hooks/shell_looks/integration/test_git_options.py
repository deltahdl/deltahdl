import subprocess
from collections.abc import Callable
from pathlib import Path

import pytest

import shell_looks

MAIN = "src/main.cpp"
MOVED = "src/moved.cpp"
EDITED = "int edited;\n"


@pytest.fixture(name="run")
def fixture_run(repository: Path, git: Callable[..., str]) -> Callable[[str], tuple[bool, bool]]:
    source = repository / MAIN
    source.write_text("int committed;\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Change it")
    known = {git(repository, "ls-files", "--stage", MAIN)}
    source.write_text("int staged;\n")
    git(repository, "add", MAIN)
    known.add(git(repository, "ls-files", "--stage", MAIN))
    source.write_text(EDITED)

    def ask(command: str) -> tuple[bool, bool]:
        name, *words = command.split()
        subprocess.run(["git", name, *words], cwd=repository, capture_output=True, check=False)
        edited = source.is_file() and source.read_text() == EDITED
        left = edited and git(repository, "ls-files", "--stage", MAIN) in known
        return shell_looks.git_leaves_files(name, words), left

    return ask


@pytest.mark.parametrize(
    "command",
    [
        f"restore --staged {MAIN}",
        f"restore -S {MAIN}",
        f"restore -qS {MAIN}",
        f"restore --staged --quiet {MAIN}",
        f"restore --staged --source=HEAD {MAIN}",
        f"restore --staged --source=@ {MAIN}",
        f"restore {MAIN} --staged",
        f"restore --staged -- {MAIN}",
        "restore --staged src",
        f"rm -f -n {MAIN}",
        f"rm --force --dry-run {MAIN}",
        f"rm -f {MAIN} -n",
        "rm -rfn src",
        f"rm -fqn {MAIN}",
        f"rm -fn --quiet {MAIN}",
        f"rm -fn --cached {MAIN}",
        f"rm -fn --ignore-unmatch {MAIN}",
        f"rm -fn -- {MAIN}",
        f"mv -n {MAIN} {MOVED}",
        f"mv --dry-run {MAIN} {MOVED}",
        f"mv {MAIN} {MOVED} -n",
        f"mv -kn {MAIN} {MOVED}",
        f"mv -vn {MAIN} {MOVED}",
        f"mv -n --verbose {MAIN} {MOVED}",
        f"mv -fn {MAIN} src/spare.cpp",
        f"mv -n --force {MAIN} src/spare.cpp",
    ],
)
def test_a_command_said_to_leave_the_files_leaves_them_and_stages_nothing_new(
    run: Callable[[str], tuple[bool, bool]], command: str
) -> None:
    assert run(command) == (True, True)


@pytest.mark.parametrize(
    "command",
    [
        f"restore {MAIN}",
        f"restore --staged --worktree {MAIN}",
        f"restore --staged --work {MAIN}",
        f"restore {MAIN} --staged -W",
        f"restore -SW {MAIN}",
        f"restore --staged --source=HEAD~1 {MAIN}",
        f"restore --staged --source HEAD~1 {MAIN}",
        f"restore -Ss HEAD~1 {MAIN}",
        f"rm -f {MAIN}",
        f"rm -f --cached {MAIN}",
        f"rm -fn --no-dry-run {MAIN}",
        f"rm -fn --no-dry {MAIN}",
        f"rm -f --ignore-unmatch -- -n {MAIN}",
        f"mv {MAIN} {MOVED}",
        f"mv -n --no-dry-run {MAIN} {MOVED}",
        f"update-index {MAIN}",
        f"update-index --refresh {MAIN}",
        f"update-index --really-refresh {MAIN}",
        f"update-index --chmod=+x {MAIN}",
        f"checkout -- {MAIN}",
    ],
)
def test_a_command_that_changes_a_file_or_stages_something_new_is_told_apart(
    run: Callable[[str], tuple[bool, bool]], command: str
) -> None:
    assert run(command) == (False, False)
