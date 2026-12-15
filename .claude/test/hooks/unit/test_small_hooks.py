from pathlib import Path

import pytest

import after_background
import citations
import guard_edit
import rules


@pytest.mark.parametrize(("event", "told"), [
    ({"tool_name": "Bash", "tool_input": {"run_in_background": True}}, True), ({"tool_name": "Monitor"}, True),
    ({"tool_name": "Bash", "tool_input": {}}, False), ({"tool_name": "Read"}, False), ({"tool_name": "Monitor", "agent_id": "a1"}, False),
])
def test_only_a_command_left_running_is_followed_by_the_waiting_rules(monkeypatch, capsys, event, told):
    monkeypatch.setattr(rules, "read_input", lambda: event)
    after_background.main()
    assert bool(capsys.readouterr().out) is told


@pytest.mark.parametrize(("name", "before", "after", "refused"), [
    ("src/a.cpp", "", 'Subclause("26.3")', True),
    ("src/a.cpp", 'Subclause("26.3")', 'Subclause("26.3") Subclause("26.3")', False),
    ("src/a.cpp", None, None, False),
    ("src/a.txt", "", 'Subclause("26.3")', False),
    ("scripts/a.cpp", "", 'Subclause("26.3")', False),
])
def test_only_a_citation_an_edit_adds_to_a_source_file_is_checked(monkeypatch, name, before, after, refused):
    monkeypatch.setattr(citations, "known_clauses", dict)
    tool_input = {"old_string": before, "new_string": after}
    assert bool(guard_edit.new_citation_problems({}, name, Path(name), tool_input)) is refused
