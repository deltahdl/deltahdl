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
    assert priorities.Level(3, "The tasks come first.", ("70",)).served(said) is expected
