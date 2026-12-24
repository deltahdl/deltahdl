import pytest

import priorities


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("cat src/main.cpp", ["src/main.cpp"]),
        ("grep -rn Name src test/src/unit lib/cpp/", ["src", "test/src/unit", "lib/cpp/"]),
        ("cat ./src/a.cpp 'src/b.h'", ["src/a.cpp", "src/b.h"]),
        ("git show origin/main:src/a.cpp", ["src/a.cpp"]),
        ("python3 scratch/src.py; ls .claude/test/src/a build/src/a", []),
        ("cat README.md", []),
    ],
)
def test_a_command_reads_the_places_in_deltahdl_it_names(command: str, expected: list[str]) -> None:
    assert priorities.SCOPE.findall(command) == expected


@pytest.mark.parametrize(
    ("said", "expected"),
    [("Refs #70", True), ("work --for 70 6.18", True), ("Refs #701", False), ("§6.70", False)],
)
def test_a_text_serves_a_level_when_it_names_open_work_of_it(said: str, expected: bool) -> None:
    assert priorities.Level(4, "The tasks come first.", ("70",)).served(said) is expected


@pytest.mark.parametrize(
    ("rank", "kind", "said", "expected"),
    [
        (3, "commit", "Mend it\n\nRefs #70\nRefs #71\nRefs #71", ["#71"]),
        (3, "commit", "Mend it\n\nRefs #70", []),
        (3, "declaration", "Refs #71", []),
        (4, "commit", "Refs #71", []),
    ],
)
def test_a_commit_starts_nothing_while_started_work_is_left(
    rank: int, kind: str, said: str, expected: list[str]
) -> None:
    level = priorities.Level(rank, "This comes first.", ("70",))
    assert level.strays(priorities.Call(kind, said)) == expected


@pytest.mark.parametrize(
    ("kind", "said", "expected"),
    [
        ("read", "", True),
        ("edit", "work --for 70", True),
        ("edit", "", False),
        ("agent", "", False),
    ],
)
def test_an_edit_rests_on_the_declaration_that_was_let_through(
    kind: str, said: str, expected: bool
) -> None:
    assert priorities.Call(kind, said).settled() is expected
