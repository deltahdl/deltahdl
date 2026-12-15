import pytest

import citations

LRM, UVM = citations.DEFAULT_DOC, citations.UVM_DOC


@pytest.fixture(autouse=True)
def known(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        citations, "known_clauses", lambda: {LRM: {"6.18", "11.4.14", "A.10"}, UVM: {"5.3"}}
    )


@pytest.mark.parametrize(("text", "expected"), [
    ("as §6.18 requires", {(LRM, "6.18")}),
    ("in Annex A.10.", {(LRM, "A.10")}),
    ("in 1800.2-2020 §5.3", {(UVM, "5.3")}),
    ("in UVM §5.3", {(UVM, "5.3")}),
    ("under 11.4.14", {(LRM, "11.4.14")}),
    ("version 1.2.3 of 9.9.9", set()),
    ("nothing", set()),
])
def test_a_citation_is_read_with_the_standard_it_names(
    text: str, expected: set[tuple[str, str]]
) -> None:
    assert citations.citations_in(text, bare=True) == expected


def test_a_number_without_a_section_sign_counts_only_when_asked_for() -> None:
    assert citations.citations_in("under 11.4.14", bare=False) == set()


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
    "§6.18 says a name shall be declared.", "The name is found.", "`shall` is a keyword.",
])
def test_a_requirement_with_its_clause_passes(text: str) -> None:
    assert not citations.uncited_problems("It", text)


def test_a_requirement_without_a_clause_is_reported() -> None:
    assert (
        "states what the standard requires without a clause"
        in citations.uncited_problems("It", "A name shall be declared.")[0]
    )


@pytest.mark.parametrize("text", [
    "# deltahdl rejects it",
    "deltahdl rejects the name; §6.18 requires a declaration first, so deltahdl meets it.",
    "§6.18 requires a declaration first.",
    "The change is small.",
    "The name is reported.",
    "deltahdl is small.",
    "The hook in .claude/hooks rejects `rm`.",
    "",
])
def test_a_statement_of_behaviour_with_its_comparison_passes(text: str) -> None:
    assert not citations.behaviour_problems("It", text)


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        (
            "deltahdl rejects the name.",
            (
                "without the clause that judges it, what that clause requires there, whether"
                " deltahdl meets or breaks it"
            ),
        ),
        (
            "deltahdl rejects the name, see §6.18.",
            "without what that clause requires there, whether deltahdl meets or breaks it",
        ),
        ("§6.18: the name is rejected.", "opens a line with a clause as its label"),
    ],
)
def test_a_statement_of_behaviour_alone_is_reported(text: str, expected: str) -> None:
    assert expected in citations.behaviour_problems("It", text)[0]
