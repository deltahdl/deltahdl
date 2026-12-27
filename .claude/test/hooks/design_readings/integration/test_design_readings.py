import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import design_readings

SCRIPT = "design_readings.py"
BODY = "module top; endmodule\n"
SEVEN = 'prints "7"'
KEY = design_readings.key_of(BODY)
SHOWN = (
    "=== IEEE 1800-2023 §6.18 A title (part 1 of 1)\nA line\n"
    "[lrm-read 1800-2023 6.18 part 1/1 lines 1]\n"
)


@pytest.fixture(name="design")
def fixture_design(scratch: Path) -> Callable[[str], Path]:
    def write(notes: str) -> Path:
        path = scratch / "one.sv"
        path.write_text(notes + BODY)
        return path

    return write


@pytest.fixture(name="hand")
def fixture_hand(run_hook: Callable[..., str], scratch: Path) -> Callable[[Path], Path]:
    def run(path: Path) -> Path:
        printed = run_hook(SCRIPT, {}, "hand", "--scratch", str(scratch), str(path))
        return Path(printed.strip())

    return run


@pytest.fixture(name="heard")
def fixture_heard(answer: Callable[..., dict[str, Any]], scratch: Path) -> Callable[..., str]:
    def send(output: str, **more: str) -> str:
        event = {
            "agent_id": "a1",
            "agent_type": "lrm-reader",
            "scratchpad_dir": str(scratch),
            "tool_response": {"stdout": output},
            **more,
        }
        return str(answer(SCRIPT, event, "hook-record").get("additionalContext", ""))

    return send


def reading(*clauses: str) -> str:
    told = {"key": KEY, "outcome": SEVEN, "clauses": list(clauses)}
    return f"[design-reading {json.dumps(told)}]\n"


def test_a_design_is_handed_over_without_what_the_session_reads_in_it(
    design: Callable[[str], Path], hand: Callable[[Path], Path], scratch: Path
) -> None:
    copy = hand(design(f"// Requires: {SEVEN}\n"))
    assert (copy, copy.read_text()) == (scratch / f"readings/{KEY}.sv", BODY)


def test_the_reading_of_the_session_is_kept_each_time_it_changes(
    design: Callable[[str], Path], hand: Callable[[Path], Path], scratch: Path
) -> None:
    for outcome in (SEVEN, SEVEN, "open"):
        hand(design(f"// Requires: {outcome}\n"))
    assert [each["said"] for each in design_readings.entries(scratch)[KEY]] == [SEVEN, "open"]


@pytest.mark.parametrize("notes", ["", "// Requires: open\n// Requires: accepted\n"])
def test_a_design_says_once_what_is_required_before_it_is_handed_over(
    design: Callable[[str], Path], exit_code: Callable[..., Any], scratch: Path, notes: str
) -> None:
    told = exit_code(SCRIPT, "hand", "--scratch", str(scratch), str(design(notes)))
    assert "does not say in one line" in str(told)


def test_a_design_that_is_not_utf_8_is_handed_over_whole(
    hand: Callable[[Path], Path], scratch: Path
) -> None:
    (scratch / "odd.sv").write_bytes(b"// Requires: open\n// \xff\n")
    assert hand(scratch / "odd.sv").read_bytes() == b"// \xff\n"


def test_a_reader_answers_with_the_clauses_it_rests_on(
    design: Callable[[str], Path], hand: Callable[[Path], Path], run_hook: Callable[..., str]
) -> None:
    copy = hand(design("// Requires: open\n"))
    assert run_hook(SCRIPT, {}, "read", str(copy), SEVEN, "--clause", "6.18") == reading("6.18")


def test_a_reader_answers_for_no_other_file(
    design: Callable[[str], Path], exit_code: Callable[..., Any]
) -> None:
    told = exit_code(SCRIPT, "read", str(design("")), SEVEN, "--clause", "6.18")
    assert "is no design that was handed" in str(told)


def test_a_reading_is_written_down_once_its_clauses_were_shown_to_the_reader(
    heard: Callable[..., str], scratch: Path
) -> None:
    heard(SHOWN)
    heard(reading("6.18"))
    kept = {"key": KEY, "outcome": SEVEN, "clauses": ["6.18"], "by": "a1"}
    assert design_readings.entries(scratch) == {KEY: [kept]}


@pytest.mark.parametrize(
    ("before", "clauses", "told"),
    [
        ("", ("6.18",), "were not shown whole to you: §6.18."),
        (SHOWN, ("6.18", "7.2"), "were not shown whole to you: §7.2."),
        (SHOWN, ("6.18",), f"Your reading of {KEY} is recorded."),
        (SHOWN + reading("6.18"), ("6.18",), "your first reading stands"),
    ],
)
def test_a_reader_is_told_what_became_of_its_reading(
    heard: Callable[..., str], before: str, clauses: tuple[str, ...], told: str
) -> None:
    heard(before)
    assert told in heard(reading(*clauses))


def test_what_another_reader_was_shown_does_not_count(heard: Callable[..., str]) -> None:
    heard(SHOWN, agent_id="a2")
    assert "were not shown whole to you" in heard(reading("6.18"))


@pytest.mark.parametrize("more", [{"agent_type": "researcher"}, {"agent_type": ""}])
def test_nobody_else_gives_a_reading(
    heard: Callable[..., str], scratch: Path, more: dict[str, str]
) -> None:
    heard(SHOWN + reading("6.18"), **more)
    assert not design_readings.entries(scratch)
