import json

import pytest

import citations
import rules

LRM, UVM = citations.DEFAULT_DOC, citations.UVM_DOC


def shown(clause, doc=LRM, part=1, parts=1, lines=2):
    body = "\n".join(f"line {number}" for number in range(lines))
    return (f"=== IEEE {doc} §{clause} A title (part {part} of {parts})\n{body}\n"
            f"[lrm-read {doc} {clause} part {part}/{parts} lines {lines}]\n")


@pytest.fixture()
def record(answer, scratch, clauses):
    def run(response, **more):
        event = {"tool_name": "Bash", "scratchpad_dir": str(scratch), "tool_response": response, **more}
        return answer("citations.py", event, "hook-record").get("additionalContext", "")

    return run


@pytest.fixture()
def event(scratch):
    return {"scratchpad_dir": str(scratch)}


@pytest.mark.parametrize(("outputs", "expected"), [
    ([shown("6.18")], {(LRM, "6.18")}),
    ([shown("6.18") + shown("5.3", UVM)], {(LRM, "6.18"), (UVM, "5.3")}),
    ([shown("6.18", part=1, parts=2)], set()),
    ([shown("6.18", part=1, parts=2), shown("6.18", part=2, parts=2)], {(LRM, "6.18")}),
    (["nothing"], set()),
])
def test_a_clause_counts_as_read_once_every_part_was_shown(record, event, outputs, expected):
    for output in outputs:
        record({"stdout": output, "stderr": ""})
    assert citations.read_clauses(event) == expected


@pytest.mark.parametrize("response", [shown("6.18"), {"stdout": None, "stderr": shown("6.18")}])
def test_the_output_is_read_wherever_claude_code_puts_it(record, event, response):
    record(response)
    assert citations.read_clauses(event) == {(LRM, "6.18")}


@pytest.mark.parametrize(("output", "expected"), [
    (shown("6.18").replace("line 0\n", ""), "Part of that lrm.py output was cut"),
    (shown("6.18").split("\n", 1)[1], "Part of that lrm.py output was cut"),
    (shown("6.18", lines=4000), "too long to be shown whole"),
])
def test_a_clause_that_was_cut_does_not_count(record, event, output, expected):
    assert (expected in record(output), citations.read_clauses(event)) == (True, set())


def test_a_spoiled_line_of_the_record_is_passed_over(record, event, scratch):
    record(shown("6.18"))
    with (scratch / "hook_stamps" / citations.LEDGER).open("a") as ledger:
        ledger.write("spoiled\n")
    assert citations.read_clauses(event) == {(LRM, "6.18")}


def test_clauses_that_were_read_can_be_declared(record, event):
    record(shown("6.18"))
    record(f"[lrm-work {LRM} 6.18]")
    assert citations.declared(event) == {(LRM, "6.18")}


def test_clauses_of_two_standards_are_declared_side_by_side(record, event):
    record(shown("6.18") + shown("5.3", UVM))
    record(f"[lrm-work {LRM} 6.18]")
    record(f"[lrm-work {UVM} 5.3]")
    assert citations.declared(event) == {(LRM, "6.18"), (UVM, "5.3")}


def test_a_clause_that_was_not_read_cannot_be_declared(record, event):
    assert ("Nothing is declared: §6.18" in record(f"[lrm-work {LRM} 6.18]"), citations.declared(event)) == (True, set())


def test_a_change_resting_on_no_clause_is_declared_with_its_reason(record, event):
    record("[lrm-work-none] format it")
    assert (citations.none_reason(event), citations.declared(event)) == ("format it", set())


def test_a_declaration_written_before_standards_were_named_still_reads(event, scratch):
    (scratch / "hook_stamps").mkdir()
    (scratch / "hook_stamps" / citations.WORK).write_text(json.dumps(["6.18"]))
    assert citations.declared(event) == {(LRM, "6.18")}


def test_a_declared_clause_that_is_no_longer_shown_is_refused(declare, scratch):
    event = declare("6.18")
    (scratch / "hook_stamps" / citations.LEDGER).unlink()
    assert "the declared §6.18 is no longer shown" in citations.change_problems(event, "This")[0]


def test_an_agents_reading_is_not_the_sessions(record, event):
    record(shown("6.18"), agent_id="a1")
    assert citations.read_clauses(event) == set()


@pytest.mark.parametrize("output", [shown("6.18"), f"[lrm-work {LRM} 6.18]", "[lrm-work-none] format it"])
def test_without_a_scratchpad_nothing_is_recorded(record, output):
    assert record(output, scratchpad_dir=None) == ""


def test_without_a_scratchpad_nothing_is_declared():
    citations.clear_work({})
    assert (citations.declared({}), citations.read_clauses({}), citations.none_reason({})) == (set(), set(), None)


def test_the_clauses_of_each_standard_come_from_its_index(clauses):
    assert citations.known_clauses() == {LRM: {"6.18", "11.4.14", "26.3", "A.10"}, UVM: {"5.3"}}


def test_the_rules_shown_are_forgotten_together(event, scratch):
    rules.first_time(event, "a b/c")
    rules.clear_stamps(event)
    assert rules.first_time(event, "a b/c")
