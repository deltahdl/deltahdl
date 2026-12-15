import json
import subprocess
import time

import pytest

import autopilot

GH = """
path = {path!r}
with open(path) as file:
    answers = json.load(file)
if answers["failures"]:
    answers["failures"] -= 1
    with open(path, "w") as file:
        json.dump(answers, file)
    sys.exit("no network")
words = sys.argv[1:]
if words[:2] == ["issue", "list"]:
    print(answers["list"])
elif words[:2] == ["issue", "view"]:
    print(json.dumps(answers["view"][words[2]]))
else:
    print(json.dumps(answers["blocked"].get(words[1].split("/")[4], [])))
"""


def issue(number, title="A title", *labels):
    return {"number": number, "title": title, "labels": [{"name": label} for label in labels]}


@pytest.fixture()
def github(tmp_path, program):
    path = tmp_path / "github.json"
    program("gh", GH.format(path=str(path)))

    def write(listed="[]", view=None, blocked=None, failures=0):
        listed = listed if isinstance(listed, str) else json.dumps(listed)
        path.write_text(json.dumps({"list": listed, "view": view or {}, "blocked": blocked or {}, "failures": failures}))

    write()
    return write


@pytest.fixture()
def on(scratch):
    def write(form="bylabel", **more):
        state = {"form": form, "loop": "Work the list.", "skip_labels": ["later"], "list_command": ["issue", "list"], **more}
        autopilot.save(scratch, state)

    return write


@pytest.fixture()
def autopilot_command(run_hook, scratch):
    def run(name, *arguments):
        return run_hook("autopilot.py", {}, name, "--scratch", str(scratch), *arguments)

    return run


@pytest.fixture()
def stop(run_hook, scratch, monkeypatch):
    waits = []
    monkeypatch.setattr(time, "sleep", waits.append)

    def run(tasks=()):
        printed = run_hook("autopilot.py", {"scratchpad_dir": str(scratch), "background_tasks": tasks}, "hook-stop")
        return json.loads(printed) if printed else {}

    run.waits = waits
    return run


@pytest.fixture()
def jq():
    def run(text, issues):
        return subprocess.run(["jq", "-r", text], input=json.dumps(issues), capture_output=True, text=True, check=True).stdout

    return run


def test_starting_records_the_loop(autopilot_command, scratch):
    autopilot_command("start", "--form", "bylabel", "--label", "memories", "--skip-label", "needs decision")
    state = autopilot.load(scratch)
    assert (state["form"], state["skip_labels"], state["list_command"][:4]) == (
        "bylabel", ["needs decision"], ["issue", "list", "--label", "memories"])


def test_starting_on_one_issue_records_that_issue(autopilot_command, scratch):
    autopilot_command("start", "--form", "byissue", "--issue", "7")
    assert autopilot.load(scratch)["group"] == [7]


def test_starting_asks_for_the_reminder(autopilot_command):
    assert "check CronList for the continue reminder" in autopilot_command("start", "--form", "byclause")


@pytest.mark.parametrize(("form", "needed"), [("byissue", "--issue"), ("byissuefloor", "--floor"), ("bylabel", "--label")])
def test_a_form_needs_what_it_works_on(exit_code, scratch, capsys, form, needed):
    exit_code("autopilot.py", "start", "--scratch", str(scratch), "--form", form)
    assert f"--form {form} needs {needed}" in capsys.readouterr().err


def test_a_group_takes_each_issue_once(autopilot_command, on):
    on(group=[7])
    assert json.loads(autopilot_command("group", "7", "8")) == [7, 8]


def test_a_group_needs_autopilot_on(autopilot_command):
    with pytest.raises(SystemExit, match="autopilot is not on"):
        autopilot_command("group", "7")


def test_stopping_forgets_the_loop(autopilot_command, on, scratch):
    on()
    autopilot_command("stop")
    assert autopilot.load(scratch) is None


@pytest.mark.parametrize(("listed", "blocked", "expected"), [
    ([], {}, "work left: none\n"),
    ([issue(7)], {}, "work left: #7\n"),
    ([issue(7)], {"7": [{"number": 9, "state": "open", "labels": ["needs decision"]}]},
     "all of it waits on a person: #7 blocked by #9\n"),
])
def test_showing_names_the_work_left(autopilot_command, on, github, listed, blocked, expected):
    on()
    github(listed, blocked=blocked)
    assert autopilot_command("show").endswith(expected)


def test_showing_says_when_autopilot_is_off(autopilot_command):
    assert autopilot_command("show") == "autopilot is not on in this session\n"


def test_the_turn_ends_when_autopilot_is_off(stop):
    assert stop() == {}


def test_the_turn_ends_when_there_is_no_scratchpad(run_hook):
    assert run_hook("autopilot.py", {}, "hook-stop") == ""


def test_the_end_check_gives_up_once_its_time_is_spent(stop, on, github, monkeypatch):
    clock = [0]
    monkeypatch.setattr(time, "monotonic", lambda: clock[0])
    monkeypatch.setattr(time, "sleep", lambda seconds: clock.append(clock.pop() + 60))
    on()
    github(failures=99)
    assert "failed after 3 tries; the last failed with gh issue list: no answer before" in stop()["systemMessage"]


def test_the_turn_ends_while_a_command_runs(stop, on, github):
    on()
    github([issue(7)])
    assert stop([{"status": "running"}]) == {}


@pytest.mark.parametrize("status", ["completed", "failed", "killed", "stopped", "cancelled", "canceled", "error", "Completed"])
def test_a_command_that_has_ended_holds_nothing_back(stop, on, github, status):
    on()
    github([issue(7)])
    assert "has work left: #7." in stop([{"status": status}])["reason"]


@pytest.mark.parametrize("tasks", [None, [1], [{"status": 1}]])
def test_tasks_that_cannot_be_read_end_the_turn_and_are_reported(stop, on, tasks):
    on()
    assert "cannot tell whether a background command runs" in stop(tasks)["systemMessage"]


@pytest.mark.parametrize(("form", "listed", "expected"), [
    ("bylabel", [issue(7), issue(8)], "has work left: #7, #8. Work the list."),
    ("bylabel", [issue(number) for number in range(1, 14)], "#11, #12 …. Work the list."),
    ("byclause", {"issues": [issue(7)]}, "has work left: #7."),
    ("bysubclause", "§6.18 #7\n", "has work left: §6.18 #7."),
])
def test_the_turn_goes_on_while_work_is_left(stop, on, github, form, listed, expected):
    on(form)
    github(listed)
    answer = stop([{"status": "completed"}])
    assert (answer["decision"], expected in answer["reason"]) == ("block", True)


@pytest.mark.parametrize(("state", "labels", "left"), [("OPEN", [], True), ("CLOSED", [], False), ("OPEN", ["later"], False)])
def test_a_group_is_worked_until_each_issue_is_closed_or_skipped(stop, on, github, state, labels, left):
    on("byissue", group=[7])
    github(view={"7": {"state": state, "labels": [{"name": label} for label in labels]}})
    assert ("has work left: #7." in stop()["reason"]) is left


@pytest.mark.parametrize(("form", "listed"), [("bylabel", []), ("byclause", "null"), ("bysubclause", "")])
def test_autopilot_finishes_once_nothing_is_left(stop, on, github, scratch, form, listed):
    on(form)
    github(listed)
    assert ("is finished" in stop()["reason"], autopilot.load(scratch)) == (True, None)


@pytest.mark.parametrize(("blocker", "stopped"), [
    ({"number": 9, "state": "open", "labels": ["needs decision"]}, True),
    ({"number": 9, "state": "open", "labels": ["later"]}, True),
    ({"number": 9, "state": "open", "labels": []}, False),
    ({"number": 9, "state": "closed", "labels": ["needs decision"]}, False),
])
def test_autopilot_stops_once_everything_waits_on_a_person(stop, on, github, scratch, blocker, stopped):
    on()
    github([issue(7)], blocked={"7": [blocker]})
    assert ("waits on a person (#7 blocked by #9)" in stop()["reason"], autopilot.load(scratch) is None) == (stopped, stopped)


def test_a_failure_is_tried_again(stop, on, github):
    on()
    github([issue(7)], failures=2)
    assert ("has work left: #7." in stop()["reason"], stop.waits) == (True, [2, 4])


@pytest.mark.parametrize(("listed", "failures", "expected"), [
    ([issue(7)], 99, "failed after 6 tries; the last failed with gh issue list: no network."),
    ('"text"', 0, "which is not a list of issues"),
    ("§6.18", 0, "JSONDecodeError"),
])
def test_a_failure_that_lasts_ends_the_turn_and_is_reported(stop, on, github, listed, failures, expected):
    on()
    github(listed, failures=failures)
    assert expected in stop()["systemMessage"]


def test_work_that_names_no_issue_is_a_failure(stop, on, github):
    on("bysubclause")
    github("§6.18")
    assert "the work-left item '§6.18' names no issue number" in stop()["systemMessage"]


ISSUES = [
    issue(1, "§6.18 a", "memories", "§6"), issue(2, "§6.3 b", "memories", "§6"), issue(3, "Reconcile deltahdl", "memories", "§6"),
    issue(4, "A tool", "memories"), issue(5, "Annex A.10 c", "memories", "Annex A"), issue(6, "§5.1 d", "memories", "§5"),
    issue(7, "Other", "memories", "dead code"),
]


def test_a_label_is_listed_bare_issues_first_then_by_clause(jq):
    assert [found["number"] for found in json.loads(jq(autopilot.LABEL_JQ.replace("{L}", "memories"), ISSUES))] == [4, 6, 3, 2, 1, 5, 7]


def test_a_floor_leaves_out_the_issues_at_or_below_it(jq):
    assert [found["number"] for found in json.loads(jq(autopilot.FLOOR_JQ.replace("{X}", "4"), ISSUES))] == [6, 5, 7]


@pytest.mark.parametrize(("issues", "label", "numbers"), [
    ([issue(1), issue(2, "a", "IEEE 1800-2023", "§5")], None, [1]),
    ([issue(1, "a", "IEEE 1800-2023", "§11"), issue(2, "a", "IEEE 1800-2023", "§6"), issue(3, "a", "IEEE 1800.2-2020", "§5")], "§6", [2]),
    ([issue(1, "a", "IEEE 1800-2023", "Annex B"), issue(2, "a", "IEEE 1800-2023", "Annex A")], "Annex A", [2]),
])
def test_a_clause_is_listed_with_its_issues(jq, issues, label, numbers):
    found = json.loads(jq(autopilot.CLAUSE_JQ, issues))
    assert (found["label"], [entry["number"] for entry in found["issues"]]) == (label, numbers)


def test_no_clause_is_listed_when_none_is_labelled(jq):
    assert json.loads(jq(autopilot.CLAUSE_JQ, [issue(1, "a", "memories")])) is None


def test_the_lowest_clause_is_listed_by_its_subclauses(jq):
    issues = [issue(number, f"Satisfy IEEE 1800-2023 §{clause}") for number, clause in ((1, "6.10"), (2, "6.9"), (3, "11.4"))]
    assert jq(autopilot.SUBCLAUSE_JQ, [*issues, issue(4, "§5.1 d")]).splitlines() == ["§6.9 #2", "§6.10 #1"]
