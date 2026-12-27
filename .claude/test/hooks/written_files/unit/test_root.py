from pathlib import Path

import pytest

import commit_files
import written_files

ROOT = Path("/work/repository")
ALL = ["src", "lib/cpp", "test/src"]


def written(command: str, folder: str = ".") -> list[str]:
    return written_files.written_scope_paths(command, ROOT / folder, ROOT)


@pytest.mark.parametrize("command", [
    "git restore .",
    "git checkout .",
    "git checkout -- .",
    "git checkout HEAD~5 -- .",
    "git restore --staged --worktree .",
    "git restore /work/repository",
    "git restore ./",
    "git restore docs/..",
    "git rm -r .",
    "git rm -rf .",
    "git rm -r --cached .",
    "cd scripts && git restore ..",
    "cd /tmp && git -C /work/repository restore .",
    "git -C scripts checkout ..",
    "D=.; git restore $D",
    "rm -rf /work/repository",
    "rm -rf /work/repository/",
    "rm -rf ../repository",
    "rm -rf /work",
    "rm -rf /work/*",
    "R=/work/repository; rm -rf $R",
    "mv /work/repository /tmp",
    "mv ../repository ../other",
    "mv /work /tmp/x",
])
def test_the_root_taken_whole_stands_for_the_three_source_folders(command: str) -> None:
    assert written(command) == ALL


@pytest.mark.parametrize(("command", "expected"), [
    ("cp -r /tmp/new/src .", ["src"]),
    ("cp -r /tmp/new/src /work/repository", ["src"]),
    ("cp -r /tmp/new/src/ ./", ALL),
    ("cp -r /tmp/new/s* .", ["src"]),
    ("cp -r /tmp/new/{docs,src} .", ["src"]),
    ("cp -rt . /tmp/new/lib", ["lib"]),
    ("D=/tmp/new/src; cp -r $D .", ["src"]),
    ("D=/tmp/new; cp -r $D/src .", ["src"]),
    ("D=.; cp -r /tmp/new/src $D", ["src"]),
    ("mv /tmp/new/test .", ["test"]),
    ("mv /tmp/new/test/ .", ["test"]),
    ("git mv docs/src .", ["src"]),
    ("git -C docs mv src ..", ["src"]),
    ("cd scripts && cp -r /tmp/new/src ..", ["src"]),
    ("cp -r /tmp/new/. .", ALL),
    ("cp -r /tmp/new/* .", ["lib", "src", "test"]),
    ("cp -r /tmp/new/ .", ALL),
    ("mv /tmp/new/* .", ["lib", "src", "test"]),
    ("cp -r /tmp/repository ..", ALL),
    ("cp -r /tmp/new/. ..", ALL),
    ("cp -r /tmp/work /", ALL),
])
def test_what_lands_in_the_root_or_above_it_is_judged_by_its_name(
    command: str, expected: list[str]
) -> None:
    assert written(command) == expected


@pytest.mark.parametrize("command", ["cp -r $D .", "for f in $(ls); do cp -r $f .; done"])
def test_a_source_whose_name_is_not_known_may_land_on_a_source_folder(command: str) -> None:
    assert [path.endswith(commit_files.UNNAMED) for path in written(command)] == [True]


@pytest.mark.parametrize("command", [
    "git restore --staged .",
    "git rm -rfn .",
    "git update-index .",
    "git mv . docs",
    "git mv notes.md .",
    "cd scripts && git restore .",
    "cd /tmp && git restore .",
    "rm -r .",
    "rm -r ./",
    "rm -rf ..",
    "rm -rf docs/..",
    "mv . /tmp",
    "mv .. /tmp",
    "rm -rf /work/other",
    "cp notes.md .",
    "mv notes.md .",
    "cp -r /tmp/new/docs .",
    "cp /tmp/*.md .",
    "cp -r /tmp/new/src ..",
    "cp -r /tmp/new/src docs",
    "D=/tmp/new/docs; cp -r $D .",
    "O=/tmp/out; rm -f $O/*",
    "D=docs; git restore ./$D",
    "D=docs; cp -r /tmp/new/$D .",
    "D=x; rm -rf ../$D",
    "S=/tmp/out; for f in a b; do cp $f $S/; done",
])
def test_the_root_goes_through_where_no_source_file_changes(command: str) -> None:
    assert written(command) == []
