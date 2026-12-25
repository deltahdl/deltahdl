import pytest

import whole_task


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("Mend #70 and #71", ["70", "71"]),
        ("Mend #70, which task #76 follows", ["70"]),
        ("Mend it as a/tool#12 does", []),
    ],
)
def test_a_task_names_its_issues_and_no_other_numbers(text: str, expected: list[str]) -> None:
    assert whole_task.ISSUE.findall(text) == expected


@pytest.mark.parametrize(
    ("body", "expected"),
    [
        ("- [ ] one\n- [ ] two\n", ["one", "two"]),
        ("- [x] shown\n* [ ] left\n", ["left"]),
        ("- [ ] one\n  goes on\n\nNo case.\n", ["one\n  goes on"]),
        ("- [ ] one\n## Done when\n", ["one"]),
        ("- a remark\n", []),
    ],
)
def test_a_case_is_an_unticked_box_with_the_lines_it_goes_on_in(
    body: str, expected: list[str]
) -> None:
    assert whole_task.CASE.findall(body) == expected


@pytest.mark.parametrize(
    ("case", "expected"),
    [
        ("one bit — Main.Returns (test_main.cpp)", ["Returns"]),
        ("one bit — Main.DISABLED_Returns", []),
        ("one bit, `s.hi`", []),
    ],
)
def test_a_case_names_a_test_by_its_plain_name(case: str, expected: list[str]) -> None:
    assert whole_task.TEST.findall(case) == expected
