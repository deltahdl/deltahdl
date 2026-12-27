from typing import Any

import pytest

import design_readings

TEXT = '// Requires: prints "7"\nmodule top; endmodule\n'
SEVEN = 'prints "7"'
EIGHT = 'prints "8"'


def by_session(outcome: str) -> dict[str, Any]:
    return {"by": "session", "said": outcome, "outcome": outcome}


def by_reader(outcome: str, name: str = "a1") -> dict[str, Any]:
    return {"by": name, "outcome": outcome}


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("open", "open"),
        (" accepted ", "accepted"),
        ("errors at 3, 5", "errors at 3, 5"),
        ("errors at 12, 7+5, 7+5", "errors at 5+7, 12"),
        ('prints "5 7"', 'prints "5 7"'),
        ('prints "5 7  \\n8\\n\\n"', 'prints "5 7\\n8"'),
        ('prints ""', 'prints ""'),
    ],
)
def test_an_outcome_has_one_form(text: str, expected: str) -> None:
    assert design_readings.outcome(text) == expected


@pytest.mark.parametrize(
    "text", ["", "prints", "prints 5 7", "errors", "errors at top", "errors at 3+", "legal"]
)
def test_nothing_else_is_an_outcome(text: str) -> None:
    with pytest.raises(ValueError):
        design_readings.outcome(text)


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        (TEXT, "module top; endmodule\n"),
        ("// Shown by A.B\n// Left open to #70\nmodule top;\n", "module top;\n"),
        ("// A remark\nmodule top;\n", "// A remark\nmodule top;\n"),
    ],
)
def test_a_reader_gets_a_design_without_its_notes(text: str, expected: str) -> None:
    assert design_readings.stripped(text) == expected


def test_a_note_does_not_change_which_design_it_is() -> None:
    assert design_readings.key_of(TEXT) == design_readings.key_of("module top; endmodule\n")


@pytest.mark.parametrize(
    ("told", "expected"),
    [
        ([], None),
        ([by_session(SEVEN)], None),
        ([by_reader(SEVEN)], None),
        ([by_session(SEVEN), by_reader(SEVEN)], SEVEN),
        ([by_session(SEVEN), by_reader(EIGHT)], None),
        ([by_session(EIGHT), by_reader(EIGHT)], None),
        ([by_session(EIGHT), by_reader(SEVEN), by_session(SEVEN)], None),
        ([by_session(EIGHT), by_reader(SEVEN), by_session(SEVEN), by_reader(SEVEN, "a2")], SEVEN),
        ([by_session(SEVEN), by_reader(EIGHT), by_reader(SEVEN, "a2")], None),
        (
            [
                by_session(SEVEN),
                by_reader(EIGHT),
                by_reader(SEVEN, "a2"),
                by_reader(SEVEN, "a3"),
            ],
            SEVEN,
        ),
    ],
)
def test_an_outcome_counts_once_a_new_reader_and_most_readers_agree(
    told: list[dict[str, Any]], expected: str | None
) -> None:
    assert design_readings.agreed(told, TEXT) == expected


def test_a_design_that_says_nothing_has_no_outcome() -> None:
    told = [by_session(SEVEN), by_reader(SEVEN)]
    assert design_readings.agreed(told, "module top; endmodule\n") is None
