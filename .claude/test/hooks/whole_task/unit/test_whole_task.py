import pytest

import whole_task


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


@pytest.mark.parametrize(
    ("changed", "expected"),
    [
        ({}, []),
        ({"70": {"a"}}, [["70"]]),
        ({"70": {"a", "b"}, "71": {"b", "c"}}, [["70", "71"]]),
        ({"70": {"a"}, "71": {"b"}}, [["70"], ["71"]]),
        ({"70": {"a"}, "71": {"b"}, "72": {"a", "b"}}, [["70", "71", "72"]]),
        ({"70": {"a"}, "71": {"b"}, "72": {"a"}, "73": {"b"}}, [["70", "72"], ["71", "73"]]),
    ],
)
def test_issues_are_grouped_by_the_files_they_share(
    changed: dict[str, set[str]], expected: list[list[str]]
) -> None:
    assert whole_task.groups(changed) == expected
