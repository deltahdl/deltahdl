import json

import pytest

import guard_task
import rules
import session_compact

MAIN = "src/main.cpp"
UNIT = "test/src/unit/test_main.cpp"


@pytest.fixture()
def edit(answer, repository, scratch, clauses):
    def run(name, agent_id="", **tool_input):
        event = {"tool_name": "Edit", "cwd": str(repository), "scratchpad_dir": str(scratch), "agent_id": agent_id,
                 "tool_input": {"file_path": str(repository / name), **tool_input}}
        return answer("guard_edit.py", event)

    return run


@pytest.fixture()
def task(run_hook, scratch):
    def run(number, status, **more):
        event = {"scratchpad_dir": str(scratch), "tool_input": {"taskId": number, "status": status}, **more}
        return run_hook("guard_task.py", event, "hook-post")

    return run


@pytest.fixture()
def compact(run_hook, scratch):
    def run(source="compact"):
        return run_hook("session_compact.py", {"source": source, "scratchpad_dir": str(scratch)})

    return run


@pytest.fixture()
def autopilot_on(scratch):
    (scratch / "autopilot.json").write_text(json.dumps({"form": "bylabel", "loop": "Work the list."}))


def test_a_command_left_running_is_followed_by_the_waiting_rules(answer):
    event = {"tool_name": "Bash", "tool_input": {"run_in_background": True}}
    assert answer("after_background.py", event)["additionalContext"] == rules.BACKGROUND_RULES


@pytest.mark.parametrize(("event", "refused"), [
    ({"agent_id": "a1", "tool_name": "Edit"}, True), ({"agent_id": "a1", "tool_name": "Read"}, False),
    ({"tool_name": "Agent", "tool_input": {"isolation": "worktree"}}, True), ({"tool_name": "Agent"}, False),
    ({"tool_name": "Edit"}, False),
])
def test_agents_are_held_to_reading(answer, event, refused):
    assert (answer("guard_agent.py", event).get("permissionDecision") == "deny") is refused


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


def test_a_finished_task_is_to_be_deleted(task):
    assert "Now delete it: call TaskUpdate on #3" in task("3", "completed")


@pytest.mark.parametrize(("steps", "held"), [
    ([("3", "completed")], "Task #3 is marked"), ([("3", "completed"), ("4", "completed")], "Task #3, #4 is marked"),
    ([("3", "completed"), ("3", "deleted")], ""), ([("3", "in_progress")], ""), ([("", "completed")], ""), ([], ""),
])
def test_the_turn_is_held_open_while_a_finished_task_is_listed(task, run_hook, scratch, steps, held):
    for number, status in steps:
        task(number, status)
    printed = run_hook("guard_task.py", {"scratchpad_dir": str(scratch)}, "hook-stop")
    assert (held in printed) if held else (printed == "")


def test_an_agents_task_is_not_recorded(task):
    assert task("3", "completed", agent_id="a1") == ""


@pytest.mark.parametrize(("status", "told"), [("completed", True), ("deleted", False)])
def test_a_task_that_cannot_be_recorded_is_reported(task, status, told):
    assert (json.dumps(guard_task.NO_SCRATCHPAD)[1:-1] in task("3", status, scratchpad_dir=None)) is told


def test_a_turn_whose_tasks_cannot_be_checked_is_reported(run_hook):
    assert json.loads(run_hook("guard_task.py", {}, "hook-stop")) == {"systemMessage": guard_task.NO_SCRATCHPAD}


def test_the_task_hook_names_what_it_takes(run_hook):
    with pytest.raises(SystemExit, match="usage: guard_task.py"):
        run_hook("guard_task.py", {}, "other")


def test_a_compaction_brings_back_the_rules(compact):
    assert compact().startswith(rules.LRM_RULES)


def test_a_compaction_forgets_what_was_shown(compact, scratch):
    event = {"scratchpad_dir": str(scratch)}
    rules.first_time(event, "a")
    compact()
    assert rules.first_time(event, "a")


@pytest.mark.parametrize("expected", ["Autopilot is on (bylabel). Work the list.", "check CronList for the continue reminder"])
def test_a_compaction_brings_back_autopilots_loop(compact, autopilot_on, expected):
    assert expected in compact()


@pytest.mark.parametrize(("text", "expected"), [
    ("In hand: #5", "reads:\nIn hand: #5\n"),
    ("x" * (session_compact.PUSH_STATE_LIMIT + 1), f"[Cut: these are the first {session_compact.PUSH_STATE_LIMIT} of its "),
])
def test_a_compaction_brings_back_the_state_of_the_pushes(compact, scratch, text, expected):
    (scratch / session_compact.PUSH_STATE).write_text(text)
    assert expected in compact()


def test_a_state_that_just_fits_is_not_cut(compact, scratch):
    (scratch / session_compact.PUSH_STATE).write_text("x" * session_compact.PUSH_STATE_LIMIT)
    assert "[Cut:" not in compact()


def test_a_new_session_with_autopilot_on_is_reminded(compact, autopilot_on):
    assert compact("startup").startswith("Autopilot is on, so check CronList")


def test_a_new_session_with_autopilot_off_is_told_nothing(compact):
    assert compact("startup") == ""
