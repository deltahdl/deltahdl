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


RUN = finished_issues.Run(
    frozenset(["Area.Passes", "Area.AlsoPasses"]),
    frozenset(["Area.Waits", "Every/Form"]),
    frozenset(["Find", "Loader::Read"]),
)


@pytest.mark.parametrize(
    ("body", "label", "expected"),
    [
        ("- `Area.DISABLED_Waits`", "§7", (True, False)),
        ("- `DISABLED_Area.Waits` and `Area.Passes`", "§7", (True, True)),
        ("- `DISABLED_Every/Form.Runs/3`", "§7", (True, False)),
        ("- `Area.Passes`: a case", "§7", (False, True)),
        ("- `Area.Gone`: a case of `s.k`", "§7", (False, False)),
        ("- `delta::(anonymous namespace)::Find(int)`", "assert-coverage-unit-tests", (True, True)),
        ("- `delta::Loader::Read`: line 3", "assert-coverage-integration-tests", (True, True)),
        ("- `delta::Loader::Write`: line 3", "assert-coverage-unit-tests", (False, True)),
        ("- `delta::Loader::Read` drops a byte", "§7", (False, False)),
        ("Nothing is named.", "assert-coverage-unit-tests", (False, False)),
        (None, "§7", (False, False)),
    ],
)
def test_the_tests_and_functions_an_issue_names_tell_how_it_stands(
    body: str | None, label: str, expected: tuple[bool, bool]
) -> None:
    answer = {"state": "OPEN", "body": body, "labels": {"nodes": [{"name": label}]}}
    told = finished_issues.still_open(answer, RUN), finished_issues.looks_solved(answer, RUN)
    assert told == expected
