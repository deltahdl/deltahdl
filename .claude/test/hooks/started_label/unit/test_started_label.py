import pytest

import started_label


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("gh issue close 70 --reason completed", True),
        ("cd /tmp && gh  issue  reopen 70", True),
        ("gh issue edit 70 --title 'Close it'", False),
        ("gh issue list --state closed", False),
        ("gh issue closed", False),
    ],
)
def test_a_command_closes_or_reopens_an_issue(command: str, expected: bool) -> None:
    assert bool(started_label.SETTLES.search(command)) is expected
