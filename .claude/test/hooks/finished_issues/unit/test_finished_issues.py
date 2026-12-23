import pytest

import finished_issues
import rules

COMMIT = "0123456789" * 4
HEADING = rules.OPEN_HEADING


@pytest.mark.parametrize(
    ("body", "expected"),
    [
        (f"A problem.\n\n{HEADING}\n\nAfter 0123456: one case has no test.\n", True),
        (f"{HEADING}\n\nAfter {COMMIT}: one case has no test.\n", True),
        (f"A problem.\r\n\r\n{HEADING}\r\n\r\nAfter 0123456: one case is left.\r\n", True),
        (f"{HEADING}\n\nAfter abcdef0 and 0123456: one case is left.\n", True),
        (f"{HEADING}\n\nAfter abcdef0: one case has no test.\n", False),
        (f"{HEADING}\n\nAfter 012345: one case has no test.\n", False),
        (f"{HEADING}\n\nOne case has no test.\n", False),
        (f"{HEADING}\n\nA case.\n\n## Commits\n\n0123456\n", False),
        ("A problem 0123456 did not solve.\n", False),
        (f"{HEADING} now\n\nAfter 0123456: one case is left.\n", False),
        ("", False),
    ],
)
def test_a_body_says_what_is_left_only_after_the_last_commit_that_names_the_issue(
    body: str, expected: bool
) -> None:
    assert finished_issues.says_what_is_left(body, COMMIT) is expected


@pytest.mark.parametrize(
    ("state", "body", "labels", "expected"),
    [
        ("OPEN", "A problem.", ["§7"], True),
        ("OPEN", None, [], True),
        ("CLOSED", "A problem.", ["§7"], False),
        ("OPEN", f"{HEADING}\n\n0123456: one case.", ["§7"], False),
        ("OPEN", "A problem.", ["§7", "needs decision"], False),
        ("OPEN", "A problem.", ["later"], False),
        ("OPEN", "A problem.", ["never"], True),
    ],
)
def test_an_open_issue_is_settled_by_its_body_or_by_a_label_that_leaves_it_to_a_person(
    state: str, body: str | None, labels: list[str], expected: bool
) -> None:
    answer = {"state": state, "body": body, "labels": {"nodes": [{"name": at} for at in labels]}}
    assert finished_issues.unsettled(answer, COMMIT, frozenset(["later"])) is expected


def test_a_number_that_is_no_issue_is_settled() -> None:
    assert not finished_issues.unsettled(None, COMMIT, frozenset())
