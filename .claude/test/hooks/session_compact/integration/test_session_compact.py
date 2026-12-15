import json

import pytest

import rules
import session_compact


@pytest.fixture()
def compact(run_hook, scratch):
    def run(source="compact"):
        return run_hook("session_compact.py", {"source": source, "scratchpad_dir": str(scratch)})

    return run


@pytest.fixture()
def autopilot_on(scratch):
    (scratch / "autopilot.json").write_text(json.dumps({"form": "bylabel", "loop": "Work the list."}))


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
