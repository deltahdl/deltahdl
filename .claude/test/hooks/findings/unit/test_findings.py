from pathlib import Path

import pytest

import findings

FILED = "https://github.com/deltahdl/deltahdl/issues/71\n"
ELSEWHERE = "https://github.com/10U-Labs-LLC/a-checker/issues/9\n"


@pytest.mark.parametrize(
    ("command", "output", "expected"),
    [
        ("gh issue create --title 'A slice crashes'", FILED, ["71"]),
        ("gh  issue create --title One; gh issue create --title One", FILED * 2, ["71"]),
        ("gh issue create --repo 10U-Labs-LLC/a-checker", ELSEWHERE, []),
        ("gh issue create --title One; gh issue edit 71 --body More", FILED, []),
        ("gh issue edit 71 --body More", FILED, []),
        ("gh issue create --title One", "no network", []),
    ],
)
def test_an_issue_filed_here_is_known_by_the_address_gh_prints(
    command: str, output: str, expected: list[str]
) -> None:
    assert findings.filed_by(command, output, "deltahdl/deltahdl") == expected


def test_nothing_is_recorded_before_the_first_issue_is_filed(tmp_path: Path) -> None:
    assert findings.recorded(tmp_path) == []


def test_nothing_is_left_to_solve_without_a_scratchpad(tmp_path: Path) -> None:
    assert findings.unsolved(tmp_path, None, [], frozenset()) == []
