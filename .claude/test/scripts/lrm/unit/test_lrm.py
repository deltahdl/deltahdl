import pytest

import lrm


@pytest.mark.parametrize(
    ("line", "expected"),
    [
        ("    3. Building blocks", ("3", "Building blocks")),
        ("    3.4 A  name ", ("3.4", "A  name")),
        ("    3.12.10 Deep", ("3.12.10", "Deep")),
        ("    Annex B", ("B", "Annex B")),
        ("    Annex B  ", ("B", "Annex B")),
        ("    B.2.1 Part", ("B.2.1", "Part")),
        ("3. At the margin", None),
        ("     3. Too deep", None),
        ("    3 No stop", None),
        ("    3.", None),
        ("    3.4", None),
        ("    Annex BB", None),
        ("    Annex B is named", None),
        ("    b.1 Small", None),
        ("", None),
    ],
)
def test_a_heading_is_known_by_its_number_and_its_indentation(
    line: str, expected: tuple[str, str] | None
) -> None:
    assert lrm.heading_of(line) == expected


@pytest.mark.parametrize(
    ("previous", "clause", "expected"),
    [
        (None, "1", True),
        (None, "2", False),
        (None, "A", False),
        ("1", "2", True),
        ("1", "1.1", True),
        ("1", "1.2", False),
        ("1", "3", False),
        ("1", "1", False),
        ("9", "10", True),
        ("1", "A", True),
        ("3.4", "3.5", True),
        ("3.4", "3.4.1", True),
        ("3.4", "4", True),
        ("3.4", "3.6", False),
        ("3.4", "5", False),
        ("3.4", "3.4.2", False),
        ("3.4.9", "3.4.10", True),
        ("3.4.9", "3.5", True),
        ("3.4.9", "4", True),
        ("3.4.9", "3.4", False),
        ("3.4.9", "3.5.1", False),
        ("3.4.9", "A", True),
        ("A", "A.1", True),
        ("A", "B", True),
        ("A.2.1", "B", True),
        ("A.2", "A.3", True),
        ("A", "C", False),
        ("B", "A", False),
        ("A.1", "2", False),
    ],
)
def test_a_heading_counts_only_where_it_comes_next(
    previous: str | None, clause: str, expected: bool
) -> None:
    assert lrm.follows(previous, clause) is expected


@pytest.mark.parametrize(
    ("written", "expected"),
    [
        ("6.18", "6.18"),
        ("§6.18", "6.18"),
        (" 6. ", "6"),
        ("Annex A", "A"),
        ("§Annex  A", "A"),
        ("A.2", "A.2"),
        ("Annex", "Annex"),
    ],
)
def test_a_clause_may_be_written_in_several_ways(written: str, expected: str) -> None:
    assert lrm.normalize(written) == expected


@pytest.mark.parametrize(
    ("count", "sizes"), [(0, [0]), (1, [1]), (180, [180]), (181, [180, 1]), (400, [180, 180, 40])]
)
def test_a_clause_is_cut_into_parts_that_hold_every_line(count: int, sizes: list[int]) -> None:
    assert [len(part) for part in lrm.parts_of([str(number) for number in range(count)])] == sizes


def test_the_parts_of_a_clause_keep_its_order() -> None:
    lines = [str(number) for number in range(400)]
    assert sum(lrm.parts_of(lines), []) == lines


@pytest.mark.parametrize(
    ("number", "expected"), [(0, None), (5, "1"), (9, "1"), (10, "2"), (19, "2"), (20, None)]
)
def test_a_line_belongs_to_the_clause_it_stands_in(number: int, expected: str | None) -> None:
    assert (
        lrm.clause_at({"1": {"start": 5, "end": 10}, "2": {"start": 10, "end": 20}}, number)
        == expected
    )


@pytest.mark.parametrize(
    "line",
    [
        "Copyright © 2023 A holder",
        "Authorized licensed use limited to: a reader",
        "  IEEE Std 1800-2023",
        "IEEE Standard for things",
        "   412",
        "Restrictions apply.",
    ],
)
def test_what_every_page_repeats_is_noise(line: str) -> None:
    assert lrm.NOISE.search(line)


@pytest.mark.parametrize(
    "line", ["    A rule of IEEE Std 1800", "    412 bits", "    12345", "    Restriction applies"]
)
def test_what_belongs_to_a_clause_is_no_noise(line: str) -> None:
    assert not lrm.NOISE.search(line)


def test_a_reason_is_declared_on_one_line(capsys: pytest.CaptureFixture[str]) -> None:
    code = lrm.work_none("  only a\n rename ")
    assert (code, capsys.readouterr().out.splitlines()[-1]) == (0, "[lrm-work-none] only a rename")


def test_a_reason_is_given_back_as_the_commit_must_carry_it(
    capsys: pytest.CaptureFixture[str],
) -> None:
    lrm.work_none("a rename")
    assert "'No clause: a rename'" in capsys.readouterr().out


@pytest.mark.parametrize("reason", ["", " \n "])
def test_an_empty_reason_declares_nothing(capsys: pytest.CaptureFixture[str], reason: str) -> None:
    code = lrm.work_none(reason)
    assert (code, capsys.readouterr().out) == (1, "")
