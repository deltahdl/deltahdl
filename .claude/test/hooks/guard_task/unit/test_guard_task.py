import pytest

import guard_task

LINE = ((), (1,), (2,))


def listed(links: tuple[tuple[int, ...], ...], begun: tuple[int, ...] = ()) -> guard_task.Tasks:
    return {
        number: guard_task.Task("Mend it", "", number in begun, frozenset(waits), True)
        for number, waits in enumerate(links, 1)
    }


def test_tasks_are_named_by_their_numbers() -> None:
    assert guard_task.describe(["1", "2"]) == "#1, #2"


@pytest.mark.parametrize(
    "links", [(), ((),), LINE, ((), (1,), (1, 2)), ((2,), (), (1,))]
)
def test_tasks_that_wait_one_on_another_stand_in_line(links: tuple[tuple[int, ...], ...]) -> None:
    assert guard_task.out_of_line(listed(links)) is None


@pytest.mark.parametrize(
    ("links", "expected"),
    [
        (((), ()), "here #1, #2 could each come first."),
        (((), (1,), (1,)), "here #2, #3 could each come after #1."),
        (((2,), (1,)), "Among the tasks #1, #2 some wait on one another"),
        (((), (3,), (2,)), "Among the tasks #2, #3 some wait on one another"),
    ],
)
def test_tasks_out_of_line_are_named(links: tuple[tuple[int, ...], ...], expected: str) -> None:
    assert expected in str(guard_task.out_of_line(listed(links)))


@pytest.mark.parametrize(
    ("links", "begun", "expected"),
    [
        ((), (), "The task list is empty."),
        (((), ()), (1,), "could each come first"),
        (LINE, (), "which is #1 (Mend it), and in progress is none."),
        (LINE, (2,), "which is #1 (Mend it), and in progress is #2."),
        (LINE, (1, 2), "which is #1 (Mend it), and in progress is #1, #2."),
    ],
)
def test_work_waits_until_the_first_task_alone_is_begun(
    links: tuple[tuple[int, ...], ...], begun: tuple[int, ...], expected: str
) -> None:
    assert expected in str(guard_task.held_back(listed(links, begun)))


def test_work_goes_on_under_the_first_task() -> None:
    assert guard_task.held_back(listed(((2,), (), (1,)), (2,))) is None


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("Mend #70 and #71", ["70", "71"]),
        ("Mend #70, which task #76 follows", ["70"]),
        ("Mend #70 after the fixes of Task #76", ["70"]),
        ("Mend it as a/tool#12 does", []),
    ],
)
def test_a_task_names_its_issues_and_no_other_numbers(text: str, expected: list[str]) -> None:
    assert guard_task.ISSUE.findall(text) == expected


@pytest.mark.parametrize(
    ("path", "expected"),
    [
        ("src/main.cpp", True),
        ("test/src/unit/test_main.cpp", True),
        ("lib/cpp/arena.h", True),
        ("src/CMakeLists.txt", False),
        ("README.md", False),
    ],
)
def test_code_is_what_a_fix_of_deltahdl_changes(path: str, expected: bool) -> None:
    assert guard_task.is_code(path) is expected
