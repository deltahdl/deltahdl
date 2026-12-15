import pytest

import rules

MAIN = "src/main.cpp"
UNIT = "test/src/unit/test_main.cpp"


@pytest.fixture()
def edit(answer, repository, scratch, clauses):
    def run(name, agent_id="", **tool_input):
        event = {"tool_name": "Edit", "cwd": str(repository), "scratchpad_dir": str(scratch), "agent_id": agent_id,
                 "tool_input": {"file_path": str(repository / name), **tool_input}}
        return answer("guard_edit.py", event)

    return run


@pytest.mark.parametrize(("name", "shown"), [(MAIN, rules.SRC_RULES), (UNIT, rules.TEST_RULES)])
def test_an_edit_with_a_clause_declared_is_shown_the_files_rules(edit, declare, name, shown):
    declare("6.18")
    assert edit(name, old_string="a", new_string="b") == {"hookEventName": "PreToolUse", "additionalContext": f"{shown}\n\n{rules.LRM_RULES}"}


def test_the_files_rules_are_shown_once(edit, declare):
    declare("6.18")
    edit(MAIN)
    assert edit(MAIN) == {}


@pytest.mark.parametrize("name", [MAIN, UNIT, "lib/cpp/a.h"])
def test_an_edit_with_no_clause_declared_is_refused(edit, name):
    assert f"This edit of {name} changes deltahdl, and no clause is declared" in edit(name)["permissionDecisionReason"]


@pytest.mark.parametrize("name", ["README.md", "scripts/tool.py", "../elsewhere.cpp"])
def test_an_edit_of_any_other_file_gets_no_answer(edit, name):
    assert edit(name, new_string='Subclause("26.3")') == {}


def test_an_agents_edit_is_left_to_the_agent_hook(edit):
    assert edit(MAIN, agent_id="a1") == {}


@pytest.mark.parametrize(("name", "tool_input", "refused"), [
    (MAIN, {"old_string": "", "new_string": 'Subclause("26.3")'}, True),
    (MAIN, {"old_string": 'Subclause("26.3")', "new_string": 'x Subclause("26.3")'}, False),
    (MAIN, {"content": 'Subclause("26.3")'}, True),
    ("src/new.cpp", {"content": 'Subclause("26.3")'}, True),
    ("src/new.cpp", {"content": None}, False),
    ("src/notes.txt", {"content": 'Subclause("26.3")'}, False),
])
def test_a_new_citation_of_an_unread_clause_is_refused(edit, declare, name, tool_input, refused):
    declare("6.18")
    assert ("cites §26.3, which has not been shown" in edit(name, **tool_input).get("permissionDecisionReason", "")) is refused
