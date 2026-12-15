import re

import pytest

from assert_subclause_citations import clause_identifiers


def test_each_form_of_identifier_is_returned() -> None:
    assert clause_identifiers("1\n6.20.3\nA\nA.1.10\n", "clauses.txt") == {
        "1", "6.20.3", "A", "A.1.10",
    }


@pytest.mark.parametrize(
    "line",
    [
        "# note",
        "  # note",
        "#",
        "",
        "   ",
        " 6.1",
        "\t6.1",
        "6.1 ",
        "6.1 # note",
        "1 2",
        "6.20.",
        ".1",
        "6..1",
        "a.1",
        "AB.1",
        "A1",
        "1.A",
    ],
)
def test_a_line_that_is_not_an_identifier_is_reported(line: str) -> None:
    message = f"clauses.txt:2: {line!r} is not a clause identifier"
    with pytest.raises(ValueError, match=f"^{re.escape(message)}$"):
        clause_identifiers(f"1\n{line}\n2\n", "clauses.txt")
