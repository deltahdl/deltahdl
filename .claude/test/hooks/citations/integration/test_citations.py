import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import citations
import lrm
import rules

LRM, UVM = citations.DEFAULT_DOC, citations.UVM_DOC
pytestmark = pytest.mark.usefixtures("clauses")


def shown(clause: str, doc: str = LRM, part: int = 1, parts: int = 1, lines: int = 2) -> str:
    body = "\n".join(f"line {number}" for number in range(lines))
    return (f"=== IEEE {doc} §{clause} A title (part {part} of {parts})\n{body}\n"
            f"[lrm-read {doc} {clause} part {part}/{parts} lines {lines}]\n")


@pytest.fixture(name="record")
def fixture_record(answer: Callable[..., dict[str, Any]], scratch: Path) -> Callable[..., str]:
    def run(response: Any, **more: Any) -> str:
        event = {
            "tool_name": "Bash",
            "scratchpad_dir": str(scratch),
            "tool_response": response,
            **more,
        }
        return str(answer("citations.py", event, "hook-record").get("additionalContext", ""))

    return run


@pytest.fixture(name="event")
def fixture_event(scratch: Path) -> dict[str, Any]:
    return {"scratchpad_dir": str(scratch)}


@pytest.mark.parametrize(("outputs", "expected"), [
    ([shown("6.18")], {(LRM, "6.18")}),
    ([shown("6.18") + shown("5.3", UVM)], {(LRM, "6.18"), (UVM, "5.3")}),
    ([shown("6.18", part=1, parts=2)], set()),
    ([shown("6.18", part=1, parts=2), shown("6.18", part=2, parts=2)], {(LRM, "6.18")}),
    (["nothing"], set()),
])
def test_a_clause_counts_as_read_once_every_part_was_shown(
    record: Callable[..., str],
    event: dict[str, Any],
    outputs: list[str],
    expected: set[tuple[str, str]],
) -> None:
    for output in outputs:
        record({"stdout": output, "stderr": ""})
    assert citations.read_clauses(event) == expected


@pytest.mark.parametrize("response", [shown("6.18"), {"stdout": None, "stderr": shown("6.18")}])
def test_the_output_is_read_wherever_claude_code_puts_it(
    record: Callable[..., str], event: dict[str, Any], response: dict[str, Any] | str
) -> None:
    record(response)
    assert citations.read_clauses(event) == {(LRM, "6.18")}


@pytest.mark.parametrize(("output", "expected"), [
    (shown("6.18").replace("line 0\n", ""), "Part of that lrm.py output was cut"),
    (shown("6.18").split("\n", 1)[1], "Part of that lrm.py output was cut"),
    (shown("6.18", lines=4000), "too long to be shown whole"),
])
def test_a_clause_that_was_cut_does_not_count(
    record: Callable[..., str], event: dict[str, Any], output: str, expected: str
) -> None:
    assert (expected in record(output), citations.read_clauses(event)) == (True, set())


def test_a_spoiled_line_of_the_record_is_passed_over(
    record: Callable[..., str], event: dict[str, Any], scratch: Path
) -> None:
    record(shown("6.18"))
    with (scratch / "hook_stamps" / citations.LEDGER).open("a") as ledger:
        ledger.write("spoiled\n")
    assert citations.read_clauses(event) == {(LRM, "6.18")}


def test_a_compaction_clears_what_counts_as_shown_but_not_what_the_session_read(
    record: Callable[..., str], event: dict[str, Any]
) -> None:
    record(shown("6.18"))
    rules.clear_stamps(event)
    assert (citations.read_clauses(event), citations.session_clauses(event)) == (
        set(),
        {(LRM, "6.18")},
    )


def test_clauses_that_were_read_can_be_declared(
    record: Callable[..., str], event: dict[str, Any]
) -> None:
    record(shown("6.18"))
    record(f"[lrm-work {LRM} 6.18]")
    assert citations.declared(event) == {(LRM, "6.18")}


def test_clauses_of_two_standards_are_declared_side_by_side(
    record: Callable[..., str], event: dict[str, Any]
) -> None:
    record(shown("6.18") + shown("5.3", UVM))
    record(f"[lrm-work {LRM} 6.18]")
    record(f"[lrm-work {UVM} 5.3]")
    assert citations.declared(event) == {(LRM, "6.18"), (UVM, "5.3")}


@pytest.mark.parametrize("work", [f"[lrm-work {LRM} 6.18]", "[lrm-work-none] format it"])
def test_the_first_declaration_is_followed_by_the_rules_for_the_change(
    record: Callable[..., str], work: str
) -> None:
    record(shown("6.18"))
    whole = "\n\n".join(["", rules.CHANGE_RULES, rules.COMMIT_RULES, rules.LRM_RULES])
    assert [record(work).endswith(whole), rules.CHANGE_RULES in record(work)] == [True, False]


def test_a_declaration_that_fails_shows_no_rules(record: Callable[..., str]) -> None:
    assert record(f"[lrm-work {LRM} 6.18]").endswith("then declare again.")


def test_a_clause_that_was_not_read_cannot_be_declared(
    record: Callable[..., str], event: dict[str, Any]
) -> None:
    assert (
        "Nothing is declared: §6.18" in record(f"[lrm-work {LRM} 6.18]"),
        citations.declared(event),
    ) == (True, set())


def test_a_change_resting_on_no_clause_is_declared_with_its_reason(
    record: Callable[..., str], event: dict[str, Any]
) -> None:
    record("[lrm-work-none] format it")
    assert (citations.none_reason(event), citations.declared(event)) == ("format it", set())


def test_a_declaration_written_before_standards_were_named_still_reads(
    event: dict[str, Any], scratch: Path
) -> None:
    (scratch / "hook_stamps").mkdir()
    (scratch / "hook_stamps" / citations.WORK).write_text(json.dumps(["6.18"]))
    assert citations.declared(event) == {(LRM, "6.18")}


def test_a_declared_clause_that_is_no_longer_shown_is_refused(
    declare: Callable[..., dict[str, Any]], scratch: Path
) -> None:
    event = declare("6.18")
    (scratch / "hook_stamps" / citations.LEDGER).unlink()
    assert "the declared §6.18 is no longer shown" in citations.change_problems(event, "This")[0]


def test_an_agents_reading_is_not_the_sessions(
    record: Callable[..., str], event: dict[str, Any]
) -> None:
    record(shown("6.18"), agent_id="a1")
    assert citations.read_clauses(event) == set()


@pytest.mark.parametrize(("agent", "expected"), [("a1", {(LRM, "6.18")}), ("a2", set())])
def test_what_an_agent_was_shown_and_declares_counts_for_that_agent_alone(
    record: Callable[..., str], event: dict[str, Any], agent: str, expected: set[citations.Clause]
) -> None:
    record(shown("6.18"), agent_id="a1")
    record(f"[lrm-work {LRM} 6.18]", agent_id="a1")
    assert citations.declared({**event, "agent_id": agent}) == expected


def test_an_agent_cannot_declare_what_the_session_was_shown(record: Callable[..., str]) -> None:
    record(shown("6.18"))
    assert "Nothing is declared" in record(f"[lrm-work {LRM} 6.18]", agent_id="a1")


def test_an_agent_gets_the_rules_for_a_change_when_it_declares(
    record: Callable[..., str]
) -> None:
    record(shown("6.18"), agent_id="a1")
    told = record(f"[lrm-work {LRM} 6.18]", agent_id="a1")
    assert rules.CHANGE_RULES[:80] in told


def test_what_a_reader_was_shown_is_left_to_the_hook_of_its_readings(
    record: Callable[..., str], event: dict[str, Any]
) -> None:
    reader = {"agent_id": "a1", "agent_type": rules.READER}
    record(shown("6.18"), **reader)
    assert citations.read_clauses({**event, **reader}) == set()


@pytest.mark.parametrize(
    "output", [shown("6.18"), f"[lrm-work {LRM} 6.18]", "[lrm-work-none] format it"]
)
def test_without_a_scratchpad_nothing_is_recorded(record: Callable[..., str], output: str) -> None:
    assert record(output, scratchpad_dir=None) == ""


def test_without_a_scratchpad_nothing_is_declared() -> None:
    citations.clear_work({})
    assert (
        (citations.declared({}), citations.read_clauses({}), citations.none_reason({}))
        == (set(), set(), None)
    )


def test_the_clauses_of_each_standard_come_from_its_index() -> None:
    assert citations.known_clauses() == {LRM: {"6.18", "11.4.14", "26.3", "A.10"}, UVM: {"5.3"}}


def test_the_indexes_of_two_layouts_count_together(
    monkeypatch: pytest.MonkeyPatch, clauses: Callable[[str], Path]
) -> None:
    monkeypatch.setattr(lrm, "LAYOUT", lrm.LAYOUT + 1)
    clauses(LRM).write_text(json.dumps({"7.4": 1}))
    assert citations.known_clauses()[LRM] == {"6.18", "7.4", "11.4.14", "26.3", "A.10"}


def test_a_change_with_no_clause_declared_is_refused(event: dict[str, Any]) -> None:
    assert citations.change_problems(event, "This")[0].startswith(
        "This changes deltahdl, and no clause is declared for the change."
    )


@pytest.mark.parametrize("work", [{"reason": "format it"}, {"names": ["6.18"]}])
def test_a_change_with_its_clauses_shown_or_its_reason_declared_passes(
    declare: Callable[..., dict[str, Any]], work: dict[str, Any]
) -> None:
    event = declare(*work.get("names", ()), reason=work.get("reason"))
    assert not citations.change_problems(event, "This")


def test_a_declaration_is_used_up(declare: Callable[..., dict[str, Any]]) -> None:
    event = declare("6.18")
    citations.clear_work(event)
    assert citations.declared(event) == set()


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("It binds under §6.18 and §26.3.", []),
        (
            "It binds under 6.18 and by 26.3.",
            [
                "The message does not cite the declared §6.18, §26.3: say what the change does"
                f" under each. {citations.CITE_FORM}"
            ],
        ),
        (
            "It binds under §6.18.",
            [
                "The message does not cite the declared §26.3: say what the change does under"
                f" each. {citations.CITE_FORM}"
            ],
        ),
        (
            "It binds under UVM §26.3 and §6.18.",
            [
                "The message does not cite the declared §26.3: say what the change does under"
                f" each. {citations.CITE_FORM}"
            ],
        ),
    ],
)
def test_a_message_cites_every_declared_clause(
    declare: Callable[..., dict[str, Any]], text: str, expected: list[str]
) -> None:
    assert citations.uncited_work_problems(declare("6.18", "26.3"), "The message", text) == expected


@pytest.mark.parametrize(
    ("text", "passes"),
    [
        ("Format it\n\nNo clause: lines  only moved\n", True),
        ("Format it\n\nNo clause: lines moved\n", False),
        ("Format it. No clause: lines only moved\n", False),
        ("", False),
    ],
)
def test_a_message_carries_the_reason_no_clause_was_declared(
    declare: Callable[..., dict[str, Any]], text: str, passes: bool
) -> None:
    event = declare(reason="lines only  moved")
    assert bool(citations.uncited_work_problems(event, "The message", text)) is not passes


@pytest.mark.parametrize(
    ("pair", "expected"),
    [
        ((LRM, "6.18"), []),
        (
            (LRM, "26.3"),
            [
                "It cites §26.3, which has not been shown from IEEE 1800-2023 since the last"
                " compaction: run python3 .claude/scripts/lrm.py show 26.3, find the sentence that"
                f" says it, and cite that, or drop the claim. {citations.CITE_FORM}"
            ],
        ),
        (
            (LRM, "5.3"),
            [
                "It cites §5.3, which IEEE 1800-2023 does not have. IEEE 1800.2-2020 has it: cite"
                " it as 1800.2-2020 §5.3 if that is the one meant."
            ],
        ),
        (
            (UVM, "99.1"),
            [
                "It cites 1800.2-2020 §99.1, which IEEE 1800.2-2020 does not have. Check the number"
                " with python3 .claude/scripts/lrm.py search."
            ],
        ),
    ],
)
def test_a_cited_clause_exists_and_was_shown(
    declare: Callable[..., dict[str, Any]], pair: tuple[str, str], expected: list[str]
) -> None:
    assert citations.unread_problems(declare("6.18"), "It", {pair}) == expected


def test_a_standard_with_no_index_here_is_not_said_to_lack_the_clause(
    declare: Callable[..., dict[str, Any]], clauses: Callable[[str], Path]
) -> None:
    clauses(UVM).unlink()
    assert (
        "has not been shown" in citations.unread_problems(declare("6.18"), "It", {(UVM, "99.1")})[0]
    )


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("See §26.3.", ["cites §26.3, which has not been shown"]),
        ("§6.18: a name is declared.", ["opens a line with a clause as its label"]),
        (
            "§26.3: a name is declared.",
            ["cites §26.3, which has not been shown", "opens a line with a clause as its label"],
        ),
        ("See §6.18.", []),
        ("The value falls from 26.3 to 11.4.14.", []),
        ("A name shall be declared, and deltahdl rejects this one.", []),
    ],
)
def test_a_text_is_read_for_unread_clauses_and_for_clauses_set_as_labels(
    declare: Callable[..., dict[str, Any]], text: str, expected: list[str]
) -> None:
    problems = citations.text_problems(declare("6.18"), "It", text)
    assert [part in problem for part, problem in zip(expected, problems, strict=True)] == [
        True
    ] * len(expected)


@pytest.mark.parametrize(
    ("path", "diff", "expected"),
    [
        (
            "src/a.cpp",
            '+  Subclause("26.3")\n+  Subclause("11.4.14")\n+  Subclause("26.3")\n',
            ["11.4.14", "26.3"],
        ),
        ("test/src/unit/a.h", '+Subclause("26.3")\n', ["26.3"]),
        ("src/a.cpp", '+Subclause("6.18")\n', []),
        ("src/a.cpp", '-Subclause("26.3")\n Subclause("26.3")\n+++ b/Subclause("26.3")\n', []),
        ("src/a.txt", '+Subclause("26.3")\n', []),
        ("scripts/a.cpp", '+Subclause("26.3")\n', []),
        ("src/a.cpp", "", []),
    ],
)
def test_every_citation_a_diff_adds_to_a_source_file_was_shown(
    declare: Callable[..., dict[str, Any]], path: str, diff: str, expected: list[str]
) -> None:
    problems = citations.diff_problems(declare("6.18"), [(path, None, set(), diff)])
    assert (
        [problem.split(" cites ")[0] for problem in problems]
        == [f'{path} (Subclause("{clause}"))' for clause in expected]
    )
