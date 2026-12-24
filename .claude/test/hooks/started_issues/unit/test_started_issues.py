import pytest

import started_issues


@pytest.mark.parametrize(
    ("message", "expected"),
    [
        ("Mend it\n\nRefs #5\nRefs #17\n", ["5", "17"]),
        ("Mend it as #5 asks, Refs #6", []),
        ("Refs #5 and #6", []),
    ],
)
def test_a_commit_names_an_issue_on_a_line_of_its_own(message: str, expected: list[str]) -> None:
    assert started_issues.REFS.findall(message) == expected


@pytest.mark.parametrize(
    ("labels", "expected"),
    [(["§7"], False), ([], False), (["§7", "needs decision"], True), (["later"], True)],
)
def test_a_label_leaves_an_issue_to_a_person(labels: list[str], expected: bool) -> None:
    answer = {"labels": {"nodes": [{"name": label} for label in labels]}}
    assert started_issues.for_a_person(answer, frozenset(["later"])) is expected
