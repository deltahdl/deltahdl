import pytest

import citations

LRM, UVM = citations.DEFAULT_DOC, citations.UVM_DOC


@pytest.mark.parametrize(("text", "expected"), [
    ("as §6.18 requires", {(LRM, "6.18")}),
    ("in Annex A.10.", {(LRM, "A.10")}),
    ("in 1800.2-2020 §5.3", {(UVM, "5.3")}),
    ("in UVM §5.3", {(UVM, "5.3")}),
    ("in §6.18 and 26.3", {(LRM, "6.18")}),
    ("nothing", set()),
])
def test_a_citation_is_read_with_the_standard_it_names(
    text: str, expected: set[tuple[str, str]]
) -> None:
    assert citations.citations_in(text) == expected


@pytest.mark.parametrize("text", ["under 11.4.14", "a value of 1.5"])
def test_a_number_without_a_section_sign_is_no_citation(text: str) -> None:
    assert citations.citations_in(text) == set()


@pytest.mark.parametrize(("pair", "name", "command"), [
    ((LRM, "6.18"), "§6.18", "python3 .claude/scripts/lrm.py show 6.18"),
    ((UVM, "5.3"), "1800.2-2020 §5.3", "python3 .claude/scripts/lrm.py --doc 1800.2-2020 show 5.3"),
])
def test_a_clause_is_named_with_its_standard(
    pair: tuple[str, str], name: str, command: str
) -> None:
    assert (citations.named(*pair), citations.show_command(*pair)) == (name, command)


def test_clauses_are_listed_in_the_standards_order() -> None:
    assert (
        citations.listed({(UVM, "5.3"), (LRM, "11.4"), (LRM, "6.18"), (LRM, "A.10")})
        == "§A.10, §6.18, §11.4, 1800.2-2020 §5.3"
    )


@pytest.mark.parametrize("text", [
    "§6.18 requires a declaration first.",
    "deltahdl rejects the name, see §6.18: it is not declared.",
    "# §6.18: a heading",
    "",
])
def test_a_clause_named_in_a_sentence_or_a_heading_is_no_label(text: str) -> None:
    assert not citations.label_problems("It", text)


@pytest.mark.parametrize("text", [
    "§6.18: the name is rejected.",
    "- **§6.18 and §26.3**: the name is rejected.",
    "The change:\n\n1. Annex A.10 (b): the name is rejected.",
])
def test_a_line_that_opens_with_a_clause_as_its_label_is_reported(text: str) -> None:
    problems = citations.label_problems("It", text)
    assert ["opens a line with a clause as its label" in problem for problem in problems] == [True]


@pytest.mark.parametrize(("path", "expected"), [
    ("src", True),
    ("src/main.cpp", True),
    ("test/src/unit", True),
    ("test", True),
    ("lib", True),
    (".", True),
    ("srcs", False),
    ("test/hooks", False),
    ("lib/python/a", False),
    ("docs/src", False),
])
def test_a_path_reaches_deltahdl_from_within_and_from_above(path: str, expected: bool) -> None:
    assert citations.reaches(path) is expected
