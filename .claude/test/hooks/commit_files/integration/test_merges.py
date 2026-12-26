from collections.abc import Callable
from pathlib import Path

import pytest

import citations
import commit_files
import guard_bash

MAIN, SPARE, NEW, NOTE = "src/main.cpp", "src/spare.cpp", "src/new.cpp", "README.md"
START, SPARED = "int main() { return 0; }\n", "static int Spare() { return 1; }\n"
OURS, THEIRS, THIRD = "int ours;\n", "int theirs;\n", "int third;\n"
Texts = dict[str, str | None]
Held = Callable[[str], list[citations.Entry]]


@pytest.fixture(name="merge")
def fixture_merge(repository: Path, git: Callable[..., str]) -> Callable[..., None]:
    def put(texts: Texts) -> None:
        for name, text in texts.items():
            (repository / name).write_text(text or "")
            if text is None:
                (repository / name).unlink()
        git(repository, "add", "--all")

    def start(sides: list[Texts], settled: Texts) -> None:
        for at, texts in enumerate(sides):
            git(repository, "switch", "--quiet", "--create", f"side{at}", "main")
            put(texts)
            git(repository, "commit", "--quiet", "--allow-empty", "--message", f"Change {at}")
        git(repository, "switch", "--quiet", "side0")
        others = [f"side{at}" for at in range(1, len(sides))]
        git(repository, "merge", "--quiet", "--no-commit", "--strategy=ours", *others)
        put(settled)

    return start


@pytest.fixture(name="held")
def fixture_held(repository: Path) -> Held:
    def read(command: str) -> list[citations.Entry]:
        calls = list(guard_bash.git_calls(command, repository, repository))
        return commit_files.entries(repository, commit_files.read(calls, repository, ()))

    return read


@pytest.mark.parametrize(
    ("sides", "settled", "expected"),
    [
        ([{}, {MAIN: THEIRS}], {}, {MAIN: START}),
        ([{}, {NEW: THEIRS}], {}, {NEW: None}),
        ([{}, {SPARE: None}], {}, {SPARE: SPARED}),
        ([{}, {MAIN: None, NEW: START}], {}, {MAIN: START, NEW: None}),
        ([{MAIN: OURS}, {MAIN: THEIRS}], {}, {MAIN: OURS}),
        ([{MAIN: OURS}, {MAIN: THEIRS}], {MAIN: THEIRS}, {MAIN: THEIRS}),
        ([{MAIN: OURS}, {MAIN: THEIRS}], {MAIN: THIRD}, {MAIN: THIRD}),
        ([{MAIN: OURS}, {MAIN: None}], {}, {MAIN: OURS}),
        ([{MAIN: None}, {MAIN: THEIRS}], {}, {MAIN: None}),
        ([{MAIN: "\0ours"}, {MAIN: "\0theirs"}], {}, {MAIN: "\0ours"}),
        ([{}, {MAIN: THEIRS}, {SPARE: THEIRS}], {}, {MAIN: START, SPARE: SPARED}),
        ([{}, {MAIN: THEIRS}, {SPARE: THEIRS}], {MAIN: THEIRS}, {MAIN: THEIRS, SPARE: SPARED}),
        ([{}, {MAIN: THEIRS}, {SPARE: THEIRS}], {SPARE: THEIRS}, {MAIN: START, SPARE: THEIRS}),
        ([{}, {NOTE: THEIRS}], {}, {NOTE: "A repository.\n"}),
        ([{MAIN: OURS}, {NOTE: THEIRS}], {NOTE: THEIRS}, {NOTE: THEIRS}),
        ([{MAIN: THEIRS}, {MAIN: THEIRS}], {}, {}),
        ([{}, {MAIN: THEIRS}], {MAIN: THEIRS}, {MAIN: THEIRS}),
    ],
)
def test_a_merge_changes_what_it_takes_and_what_it_drops(
    merge: Callable[..., None], held: Held, sides: list[Texts], settled: Texts, expected: Texts
) -> None:
    merge(sides, settled)
    assert {path: text for path, text, _, _ in held("git commit -m x")} == expected


@pytest.mark.parametrize(
    ("sides", "line", "gained"),
    [
        ([{}, {MAIN: THEIRS}], "-int theirs;", {1}),
        ([{MAIN: OURS}, {MAIN: THEIRS}], "-int theirs;", set()),
        ([{MAIN: OURS}, {MAIN: None}], "+int ours;", {1}),
    ],
)
def test_what_a_merge_drops_is_shown_against_the_other_side(
    merge: Callable[..., None], held: Held, sides: list[Texts], line: str, gained: set[int]
) -> None:
    merge(sides, {})
    found = [(line in diff.splitlines(), added) for _, _, added, diff in held("git commit -m x")]
    assert found == [(True, gained)]


@pytest.mark.parametrize("command", ["git commit -am x", "git add src && git commit -m x"])
def test_a_file_a_merge_takes_in_as_it_runs_is_shown_against_the_other_side(
    merge: Callable[..., None], held: Held, repository: Path, command: str
) -> None:
    merge([{}, {MAIN: THEIRS}], {MAIN: THEIRS})
    (repository / MAIN).write_text(START)
    assert [(path, text, added) for path, text, added, _ in held(command)] == [(MAIN, START, {1})]


def test_a_merge_is_compared_with_the_other_side_though_the_command_may_amend(
    merge: Callable[..., None], held: Held
) -> None:
    merge([{}, {MAIN: THEIRS}], {})
    assert [path for path, *_ in held("git commit -m x || git commit --amend")] == [MAIN]


def test_an_amended_merge_is_compared_with_the_other_side(
    merge: Callable[..., None], held: Held, repository: Path, git: Callable[..., str]
) -> None:
    merge([{}, {MAIN: THEIRS}], {})
    git(repository, "commit", "--quiet", "--message", "Merge it")
    assert [path for path, *_ in held("git commit --amend")] == [MAIN]


def test_a_merge_is_looked_for_in_the_worktree_it_is_made_in(
    repository: Path, git: Callable[..., str], tmp_path: Path
) -> None:
    git(repository, "worktree", "add", "--quiet", "-b", "other", str(tmp_path / "tree"))
    git(repository, "commit", "--quiet", "--allow-empty", "--message", "Change nothing")
    git(tmp_path / "tree", "merge", "--quiet", "--no-ff", "--no-commit", "main")
    found = [commit_files.merging(root) for root in (tmp_path / "tree", repository)]
    assert found == [git(repository, "rev-parse", "main").split(), []]
