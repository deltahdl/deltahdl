import os
import shutil
import subprocess
from collections.abc import Iterator
from pathlib import Path

import pytest

import written_files

ALL = {"src", "lib/cpp", "test/src"}
S = "src/spare.cpp"
LOSES = [
    "git reset --hard",
    "git reset -q --hard HEAD",
    "git reset --merge",
    "M=--hard; git reset $M",
    "git checkout -f",
    "git checkout -qf main --",
    "git checkout -f -b new",
    "yes | git checkout -p",
    "yes | git restore --patch",
    "git switch -f main",
    "git switch --discard-changes main",
    "git read-tree -u --reset HEAD",
    "git checkout-index -af",
    "git stash",
    "git stash -u",
    "git stash push -m src",
    "git stash save src",
    "git clean -f",
    "cd docs && git clean -fd :/",
]
BRINGS = [
    "git checkout ahead",
    "git checkout -q --detach ahead",
    "git checkout -b new ahead",
    "git switch ahead",
    "git switch -c new ahead",
    "git switch --orphan new",
    "git fetch -q . ahead; git checkout -q FETCH_HEAD",
    "git reset --hard ahead",
    "git reset --keep ahead",
    "git read-tree -m -u HEAD ahead",
    "git merge --ff-only ahead",
    "git merge --no-commit --no-ff ahead",
    "git merge --squash ahead",
    "git pull -q --ff-only . ahead",
    "git rebase -q ahead",
    "git rebase -q --onto ahead HEAD",
    "git cherry-pick --no-commit ahead",
    "git revert --no-commit HEAD",
    "git revert --no-commit HEAD~2..HEAD",
    "git stash pop",
    "git stash apply -q stash@{0}",
    "git stash branch new",
    "git sparse-checkout set docs",
]
LISTS = [
    f"echo {S} | git checkout --pathspec-from-file=-",
    f"echo {S} | git checkout HEAD --pathspec-from-file -",
    f"git restore --pathspec-from-file=- <<< {S}",
    f"echo {S} > LIST; git restore --pathspec-from-file=LIST",
    "git ls-files src | git rm -qf --pathspec-from-file=-",
    "git diff --name-only | git stash push --pathspec-from-file=-",
    "git diff --name-only | git checkout-index -f --stdin",
    "git diff --name-only | sort > LIST; git restore --pathspec-from-file=LIST",
]
NAMES = [
    ("git stash push src", ["src"]),
    (f"git stash -- {S}", [S]),
    (f"git checkout-index -f {S}", [S]),
    ("git checkout-index -af --prefix=src/", ["src"]),
    ("cd src && git clean -f", ["src"]),
    ("git clean -f src docs", ["src"]),
]
Trees = dict[str, Path]


def run(folder: Path, *arguments: str) -> None:
    subprocess.run(["git", "-C", str(folder), *arguments], capture_output=True, check=True)


def put(root: Path, *names: str, text: str) -> None:
    for name in names:
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(f"{text}\n")


def commit(root: Path, name: str, text: str) -> None:
    put(root, name, text=text)
    run(root, "add", name)
    run(root, "commit", "-q", "-m", text)


@pytest.fixture(name="trees", scope="module")
def fixture_trees(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Trees]:
    base = tmp_path_factory.mktemp("trees")
    clean, dirty = base / "clean", base / "dirty"
    with pytest.MonkeyPatch.context() as patch:
        for name in [name for name in os.environ if name.startswith("GIT_")]:
            patch.delenv(name)
        for name in ("GIT_CONFIG_GLOBAL", "GIT_CONFIG_SYSTEM"):
            patch.setenv(name, os.devnull)
        clean.mkdir()
        run(clean, "init", "-q", "-b", "main")
        run(clean, "config", "user.name", "A Tester")
        run(clean, "config", "user.email", "tester@example.com")
        put(clean, "src/main.cpp", "docs/a", "lib/cpp/a.h", "test/src/a.cpp", text="one")
        run(clean, "add", ".")
        commit(clean, S, "one")
        commit(clean, "src/main.cpp", "two")
        commit(clean, "src/main.cpp", "three")
        run(clean, "update-ref", "refs/remotes/origin/main", "HEAD")
        run(clean, "checkout", "-q", "-b", "ahead")
        commit(clean, "src/main.cpp", "ahead")
        run(clean, "checkout", "-q", "-b", "notes", "main")
        commit(clean, "docs/a", "noted")
        run(clean, "checkout", "-q", "main")
        put(clean, S, text="kept")
        run(clean, "stash", "-q")
        shutil.copytree(clean, dirty)
        put(dirty, "src/main.cpp", text="staged")
        run(dirty, "add", "src/main.cpp")
        put(dirty, S, "src/new.cpp", "docs/new", text="changed")
        yield {"clean": clean, "dirty": dirty}


def written(command: str, root: Path, folder: str = ".") -> list[str]:
    text = command.replace("LIST", str(root.parent / "list"))
    return written_files.written_scope_paths(text, root / folder, root)


def sources(root: Path) -> dict[str, str]:
    return {
        str(path.relative_to(root)): path.read_text()
        for scope in sorted(ALL)
        for path in (root / scope).rglob("*")
        if path.is_file()
    }


@pytest.mark.parametrize(
    ("state", "command"),
    [*(("dirty", each) for each in [*LOSES, *LISTS, *dict(NAMES)]),
     *(("clean", each) for each in BRINGS)],
)
def test_git_changes_a_source_file_by_each_command_that_is_held(
    trees: Trees, tmp_path: Path, state: str, command: str
) -> None:
    root = tmp_path / "copy"
    shutil.copytree(trees[state], root)
    run(root, "status")
    before = sources(root)
    text = command.replace("LIST", str(tmp_path / "list"))
    subprocess.run(["bash", "-c", text], cwd=root, capture_output=True, check=False)
    assert sources(root) != before


@pytest.mark.parametrize("command", LOSES)
def test_a_command_that_throws_changes_away_reaches_every_source_folder(
    trees: Trees, command: str
) -> None:
    assert ALL <= set(written(command, trees["dirty"]))


@pytest.mark.parametrize("command", [
    *BRINGS,
    "git checkout nowhere",
    "git bisect start ahead HEAD~1",
    "git bisect replay file",
    "git filter-branch --tree-filter ls",
    "git read-tree -u --prefix=src/ HEAD~1",
    "git subtree pull -P a b c",
    "git pull",
    "git switch $BRANCH",
    "git merge",
    "git rebase",
    "git --git-dir=.git reset --hard",
    "git --work-tree=. switch main",
])
def test_a_command_that_brings_other_contents_in_reaches_every_source_folder(
    trees: Trees, command: str
) -> None:
    assert ALL <= set(written(command, trees["clean"]))


@pytest.mark.parametrize("command", LISTS)
def test_a_command_given_a_list_of_paths_names_what_the_list_may_hold(
    trees: Trees, command: str
) -> None:
    assert written(command, trees["dirty"])


@pytest.mark.parametrize(("command", "expected"), NAMES)
def test_a_command_that_names_source_files_names_them(
    trees: Trees, command: str, expected: list[str]
) -> None:
    assert written(command, trees["dirty"]) == expected


@pytest.mark.parametrize("text", ['"src/a\\303.cpp"', "$(ls)", "`ls`", "docs/a.md\n$(ls)"])
def test_a_list_that_cannot_be_read_may_hold_every_source_file(trees: Trees, text: str) -> None:
    command = f"cat > LIST <<EOF\n{text}\nEOF\ngit restore --pathspec-from-file=LIST"
    assert ALL <= set(written(command, trees["dirty"]))


def test_a_list_that_is_not_there_may_hold_every_source_file(trees: Trees) -> None:
    assert ALL <= set(written("git restore --pathspec-from-file=none", trees["dirty"]))


def test_a_list_nothing_known_hands_over_may_hold_every_source_file(trees: Trees) -> None:
    assert ALL <= set(written("git restore --pathspec-from-file=-", trees["dirty"]))


@pytest.mark.parametrize("command", [
    "git reset",
    "git reset --soft HEAD~1",
    "git stash list",
    "git stash show -p",
    "git stash drop",
    "git stash push docs/a",
    "git stash -m src -- docs",
    "git clean -n",
    "git clean -fn src",
    "git clean -f docs",
    "cd docs && git clean -f",
    "git read-tree HEAD",
    "git read-tree -n -u HEAD",
    "git checkout-index -a --temp",
    "git checkout-index -af --prefix=/tmp/x/",
    "git checkout docs/a",
    "git checkout HEAD docs/a",
    "git checkout HEAD",
    "git checkout -b new",
    "git restore",
    "git restore -p docs/a",
    "git restore --staged --pathspec-from-file=none",
    "git rm --cached --pathspec-from-file=none",
    "echo docs/a | git restore --pathspec-from-file=-",
    "echo docs/a > LIST; git checkout --pathspec-from-file=LIST",
    "git rebase --continue",
    "git merge --quit",
    "git cherry-pick --quit",
    "git reset --hard -h",
    "git pull --dry-run",
    "git bisect log",
    "git sparse-checkout list",
])
def test_a_command_that_changes_no_source_file_goes_through(trees: Trees, command: str) -> None:
    assert not written(command, trees["dirty"])


@pytest.mark.parametrize("command", [
    "git reset --hard",
    "git reset --hard HEAD~1",
    "git checkout -f",
    "git stash",
    "git clean -fd",
    "git checkout-index -af",
    "git merge --abort",
    "git rebase --abort",
    "git revert --abort",
])
def test_nothing_is_thrown_away_where_no_source_file_is_changed(
    trees: Trees, command: str
) -> None:
    assert not written(command, trees["clean"])


@pytest.mark.parametrize("command", [
    "git checkout HEAD~1",
    "git checkout -",
    "git switch --detach HEAD~1",
    "git switch origin/main",
    "git switch notes",
    "git merge --ff-only notes",
    "git merge --no-commit notes",
    "git rebase -i origin/main",
    "git rebase --root",
    "git cherry-pick --no-commit notes",
    "git revert --no-commit notes",
    "git bisect start HEAD HEAD~2",
])
def test_a_commit_whose_source_files_were_judged_may_be_gone_to(
    trees: Trees, command: str
) -> None:
    assert not written(command, trees["clean"])


@pytest.mark.parametrize("command", [
    f"git rebase --exec 'rm {S}' HEAD~1",
    f"git bisect run rm {S}",
])
def test_what_git_runs_for_each_commit_is_read(trees: Trees, command: str) -> None:
    assert written(command, trees["clean"]) == [S]


def test_a_stash_that_holds_no_source_file_may_be_taken_back(trees: Trees, tmp_path: Path) -> None:
    root = tmp_path / "copy"
    shutil.copytree(trees["clean"], root)
    put(root, "docs/a", text="kept")
    run(root, "stash", "-q")
    assert not written("git stash pop", root)


@pytest.mark.parametrize("command", ["git reset --hard", "git pull", "git stash pop"])
@pytest.mark.parametrize("place", ["away", "root/build/inner"])
def test_another_repository_is_left_alone(command: str, place: str, tmp_path: Path) -> None:
    (tmp_path / place / ".git").mkdir(parents=True)
    root = tmp_path / "root"
    assert not written(f"git -C {tmp_path / place} {command.removeprefix('git ')}", root)


def test_a_folder_that_is_not_known_may_be_the_repository(trees: Trees) -> None:
    assert written("cd $X && git reset --hard", trees["clean"])
