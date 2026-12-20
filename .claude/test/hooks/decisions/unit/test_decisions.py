import pytest

import citations
import decisions
import shell_reader

LRM, UVM = citations.DEFAULT_DOC, citations.UVM_DOC
pytestmark = pytest.mark.usefixtures("clauses")


@pytest.mark.parametrize(
    ("words", "expected"),
    [
        ("--label a --add-label b,c -l d", ["a", "b,c", "d"]),
        ("--label=a --add-label=b -lc", ["a", "b", "c"]),
        ("--title l --remove-label a", []),
        ("5 --label", [""]),
    ],
)
def test_a_label_is_read_however_gh_takes_it(words: str, expected: list[str]) -> None:
    assert decisions.options(shell_reader.read(words))["label"] == expected


@pytest.mark.parametrize(
    ("items", "expected"),
    [
        ("- §6.18 says what such a type is.", {(LRM, "6.18")}),
        ("- §6.18 and §26.3 speak of other things altogether.", {(LRM, "6.18"), (LRM, "26.3")}),
        ("- Annex A gives the syntax, which is no help.", {(LRM, "A")}),
        ("- UVM §5.3 says nothing of such a call.", {(UVM, "5.3")}),
        ("- §6.18\n- §26.3, Annex A and §11.4.14", set()),
        ("- §6.18: read\n- §26.3 says how a name is imported.", {(LRM, "26.3")}),
        ("", set()),
    ],
)
def test_a_clause_is_answered_for_by_an_item_that_says_something(
    items: str, expected: set[citations.Clause]
) -> None:
    before, after = "§11.4.14 is named before it.", "## Cases\n\n- §7 is named after it, too.\n"
    body = f"{before}\n\n## What each related clause gives\n\n{items}\n\n{after}"
    assert decisions.answered(body) == expected


def test_a_body_with_no_section_answers_for_no_clause() -> None:
    assert decisions.answered("- §6.18 says what such a type is.\n") == set()


@pytest.mark.parametrize(
    ("output", "expected"),
    [
        ("title:\tA title\nlabels:\t§6, needs decision\n", True),
        ("labels:\tneeds decision, §6\n", True),
        ("13220\tOPEN\tA title\t§6, needs decision\t2026-12-20\n", True),
        ('{"labels":[{"name":"needs decision"}]}', True),
        ("§6\nneeds decision\n", True),
        ("labels:\t§6\n--\nIt needs decision by someone.\n", False),
        ("It is labelled 'needs decision'.\n", False),
    ],
)
def test_the_label_is_told_from_the_words(output: str, expected: bool) -> None:
    assert (decisions.LABELLED.search(output) is not None) is expected
