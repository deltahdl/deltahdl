import json
import subprocess
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import autopilot
import rules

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


RESEARCHED = "What is asked.\n\n## What each related clause gives\n\n- §6.18 says no more.\n"


WAITING = json.dumps({"stops": [
    {"name": "Area", "said": "a", "charged": "b", "waits": {"#5": ["later"]}}
]})


def issue(number: int, *described: str) -> dict[str, Any]:
    title, *labels = described or ("A title",)
    return {"number": number, "title": title, "labels": [{"name": label} for label in labels]}


@pytest.fixture(name="github")
def fixture_github(tmp_path: Path, program: Callable[[str, str], Path]) -> Callable[..., None]:
    path = tmp_path / "github.json"
    program("gh", GH.format(path=str(path)))

    def write(
        listed: Any = "[]",
        view: dict[str, Any] | None = None,
        blocked: dict[str, Any] | None = None,
        failures: int = 0,
    ) -> None:
        listed = listed if isinstance(listed, str) else json.dumps(listed)
        path.write_text(
            json.dumps(
                {"list": listed, "view": view or {}, "blocked": blocked or {}, "failures": failures}
            )
        )

    write()
    return write


@pytest.fixture(name="on")
def fixture_on(scratch: Path) -> Callable[..., None]:
    def write(form: str = "bylabel", **more: Any) -> None:
        state = {
            "form": form,
            "loop": "Work the list.",
            "skip_labels": ["later"],
            "list_command": ["issue", "list"],
            **more,
        }
        autopilot.save(scratch, state)

    return write


@pytest.fixture(name="working")
def fixture_working(on: Callable[..., None], github: Callable[..., None]) -> Callable[..., None]:
    def start(form: str = "bylabel", **answers: Any) -> None:
        on(form)
        github(**answers)

    return start


@pytest.fixture(name="autopilot_command")
def fixture_autopilot_command(run_hook: Callable[..., str], scratch: Path) -> Callable[..., str]:
    def run(name: str, *arguments: str) -> str:
        return run_hook("autopilot.py", {}, name, "--scratch", str(scratch), *arguments)

    return run


@pytest.fixture(name="waits", autouse=True)
def fixture_waits(monkeypatch: pytest.MonkeyPatch) -> list[float]:
    waited: list[float] = []
    monkeypatch.setattr(time, "sleep", waited.append)
    return waited


@pytest.fixture(name="stop")
def fixture_stop(
    run_hook: Callable[..., str], scratch: Path, repository: Path
) -> Callable[..., dict[str, Any]]:
    def run(tasks: Any = ()) -> dict[str, Any]:
        event = {
            "cwd": str(repository), "scratchpad_dir": str(scratch), "background_tasks": tasks
        }
        printed = run_hook("autopilot.py", event, "hook-stop")
        return json.loads(printed) if printed else {}

    return run


@pytest.mark.usefixtures("ci_runs")
def test_the_turn_ends_while_ci_runs_whatever_is_left(
    working: Callable[..., None], stop: Callable[..., dict[str, Any]]
) -> None:
    working(listed=[issue(7)])
    assert not stop()


@pytest.mark.parametrize(
    ("record", "told"),
    [
        (
            '{"stops": [{"name": "Suite.Case", "said": "it failed", "charged": "a"}]}',
            f"Autopilot's list waits. {rules.RED_RULES} The failures: Suite.Case. Continue",
        ),
        ('{"stops": []}', "Autopilot (bylabel) has work left: #7."),
        (WAITING, "Autopilot (bylabel) has work left: #7."),
        ("{", "Autopilot cannot read what the last verdict of judge_run.py"),
    ],
)
def test_the_list_waits_until_ci_passes(
    working: Callable[..., None],
    stop: Callable[..., dict[str, Any]],
    repository: Path,
    record: str,
    told: str,
) -> None:
    (repository / ".git/judge_run.json").write_text(record)
    working(listed=[issue(7)])
    assert list(stop().values())[-1].startswith(told)


BLOCKED = {"7": [{"number": 9, "state": "open", "labels": ["later"], "body": RESEARCHED}]}


@pytest.mark.parametrize("answers", [{}, {"listed": [issue(7)], "blocked": BLOCKED}])
@pytest.mark.parametrize("record", [WAITING, '{"stops": []}'])
def test_the_closing_report_names_the_failures_that_wait(
    working: Callable[..., None],
    stop: Callable[..., dict[str, Any]],
    repository: Path,
    answers: dict[str, Any],
    record: str,
) -> None:
    (repository / ".git/judge_run.json").write_text(record)
    working(**answers)
    named = "each waits on: Area (#5). Name them in the report" in stop()["reason"]
    assert named is (record == WAITING)


@pytest.fixture(name="jq")
def fixture_jq() -> Callable[[str, list[dict[str, Any]]], str]:
    def run(text: str, issues: list[dict[str, Any]]) -> str:
        return subprocess.run(
            ["jq", "-r", text], input=json.dumps(issues), capture_output=True, text=True, check=True
        ).stdout

    return run


def test_starting_records_the_loop(autopilot_command: Callable[..., str], scratch: Path) -> None:
    autopilot_command(
        "start", "--form", "bylabel", "--label", "memories", "--skip-label", "needs decision"
    )
    state = autopilot.load(scratch) or {}
    assert (state["form"], state["skip_labels"], state["list_command"][:4]) == (
        "bylabel", ["needs decision"], ["issue", "list", "--label", "memories"])


def test_starting_on_one_issue_records_that_issue(
    autopilot_command: Callable[..., str], scratch: Path
) -> None:
    autopilot_command("start", "--form", "byissue", "--issue", "7")
    assert (autopilot.load(scratch) or {})["group"] == [7]


def test_starting_asks_for_the_reminder(autopilot_command: Callable[..., str]) -> None:
    assert "check CronList for the continue reminder" in autopilot_command(
        "start", "--form", "byclause"
    )


@pytest.mark.parametrize(
    ("form", "needed"),
    [("byissue", "--issue"), ("byissuefloor", "--floor"), ("bylabel", "--label")],
)
def test_a_form_needs_what_it_works_on(
    exit_code: Callable[..., Any],
    scratch: Path,
    capsys: pytest.CaptureFixture[str],
    form: str,
    needed: str,
) -> None:
    exit_code("autopilot.py", "start", "--scratch", str(scratch), "--form", form)
    assert f"--form {form} needs {needed}" in capsys.readouterr().err


def test_a_group_takes_each_issue_once(
    autopilot_command: Callable[..., str], on: Callable[..., None]
) -> None:
    on(group=[7])
    assert json.loads(autopilot_command("group", "7", "8")) == [7, 8]


def test_a_group_needs_autopilot_on(autopilot_command: Callable[..., str]) -> None:
    with pytest.raises(SystemExit, match="autopilot is not on"):
        autopilot_command("group", "7")


def test_stopping_forgets_the_loop(
    autopilot_command: Callable[..., str], on: Callable[..., None], scratch: Path
) -> None:
    on()
    autopilot_command("stop")
    assert autopilot.load(scratch) is None


@pytest.mark.parametrize(
    ("answers", "expected"),
    [
        ({"listed": []}, "work left: none\n"),
        ({"listed": [issue(7)]}, "work left: #7\n"),
        (
            {
                "listed": [issue(7)],
                "blocked": {
                    "7": [
                        {
                            "number": 9,
                            "state": "open",
                            "labels": ["needs decision"],
                            "body": RESEARCHED,
                        }
                    ]
                },
            },
            "all of it waits on a person: #7 blocked by #9\n",
        ),
    ],
)
def test_showing_names_the_work_left(
    autopilot_command: Callable[..., str],
    working: Callable[..., None],
    answers: dict[str, Any],
    expected: str,
) -> None:
    working(**answers)
    assert autopilot_command("show").endswith(expected)


def test_showing_says_when_autopilot_is_off(autopilot_command: Callable[..., str]) -> None:
    assert autopilot_command("show") == "autopilot is not on in this session\n"


def test_the_turn_ends_when_autopilot_is_off(stop: Callable[..., dict[str, Any]]) -> None:
    assert stop() == {}


def test_the_turn_ends_when_there_is_no_scratchpad(run_hook: Callable[..., str]) -> None:
    assert run_hook("autopilot.py", {}, "hook-stop") == ""


def test_the_end_check_gives_up_once_its_time_is_spent(
    stop: Callable[..., dict[str, Any]],
    on: Callable[..., None],
    github: Callable[..., None],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    clock = [0]
    monkeypatch.setattr(time, "monotonic", lambda: clock[0])
    monkeypatch.setattr(
        time, "sleep", lambda seconds: clock.append(clock.pop() + (60 if seconds >= 1 else 0))
    )
    on()
    github(failures=99)
    assert (
        "failed after 3 tries; the last failed with gh issue list: no answer before" in stop()[
            "systemMessage"
        ]
    )


def test_the_turn_ends_while_a_command_runs(
    stop: Callable[..., dict[str, Any]], working: Callable[..., None]
) -> None:
    working(listed=[issue(7)])
    assert stop([{"status": "running"}]) == {}


@pytest.mark.parametrize(
    "status",
    ["completed", "failed", "killed", "stopped", "cancelled", "canceled", "error", "Completed"],
)
def test_a_command_that_has_ended_holds_nothing_back(
    stop: Callable[..., dict[str, Any]],
    working: Callable[..., None],
    status: str,
) -> None:
    working(listed=[issue(7)])
    assert "has work left: #7." in stop([{"status": status}])["reason"]


@pytest.mark.parametrize("tasks", [None, [1], [{"status": 1}]])
def test_tasks_that_cannot_be_read_end_the_turn_and_are_reported(
    stop: Callable[..., dict[str, Any]],
    on: Callable[..., None],
    tasks: list[dict[str, Any] | int] | None,
) -> None:
    on()
    assert "cannot tell whether a background command runs" in stop(tasks)["systemMessage"]


@pytest.mark.parametrize(("work", "expected"), [
    (("bylabel", [issue(7), issue(8)]), "has work left: #7, #8. Work the list."),
    (("bylabel", [issue(number) for number in range(1, 14)]), "#11, #12 …. Work the list."),
    (("byclause", {"issues": [issue(7)]}), "has work left: #7."),
    (("bysubclause", "§6.18 #7\n"), "has work left: §6.18 #7."),
])
def test_the_turn_goes_on_while_work_is_left(
    stop: Callable[..., dict[str, Any]],
    on: Callable[..., None],
    github: Callable[..., None],
    work: tuple[str, dict[str, Any]] | tuple[str, list[dict[str, Any]]] | tuple[str, str],
    expected: str,
) -> None:
    on(work[0])
    github(work[1])
    answer = stop([{"status": "completed"}])
    assert (answer["decision"], expected in answer["reason"]) == ("block", True)


@pytest.mark.parametrize(
    ("shown", "left"),
    [
        ({"state": "OPEN", "labels": []}, True),
        ({"state": "CLOSED", "labels": []}, False),
        ({"state": "OPEN", "labels": [{"name": "later"}]}, False),
    ],
)
def test_a_group_is_worked_until_each_issue_is_closed_or_skipped(
    stop: Callable[..., dict[str, Any]],
    on: Callable[..., None],
    github: Callable[..., None],
    shown: dict[str, Any],
    left: bool,
) -> None:
    on("byissue", group=[7])
    github(view={"7": shown})
    assert ("has work left: #7." in stop()["reason"]) is left


@pytest.mark.parametrize("work", [("bylabel", []), ("byclause", "null"), ("bysubclause", "")])
def test_autopilot_finishes_once_nothing_is_left(
    stop: Callable[..., dict[str, Any]],
    on: Callable[..., None],
    github: Callable[..., None],
    scratch: Path,
    work: tuple[str, list[str]] | tuple[str, str],
) -> None:
    on(work[0])
    github(work[1])
    assert ("is finished" in stop()["reason"], autopilot.load(scratch)) == (True, None)


@pytest.mark.parametrize("label", ["needs decision", "later"])
def test_autopilot_stops_once_everything_waits_on_a_person(
    stop: Callable[..., dict[str, Any]],
    on: Callable[..., None],
    github: Callable[..., None],
    scratch: Path,
    label: str,
) -> None:
    on()
    blocker = {"number": 9, "state": "open", "labels": [label], "body": RESEARCHED}
    github([issue(7)], blocked={"7": [blocker]})
    assert (
        ("waits on a person (#7 blocked by #9)" in stop()["reason"], autopilot.load(scratch))
        == (True, None)
    )


@pytest.mark.parametrize(
    "blocker",
    [
        {"state": "open", "labels": []},
        {"state": "closed", "labels": ["needs decision"], "body": RESEARCHED},
        {"state": "open", "labels": ["needs decision"], "body": "What is asked."},
        {"state": "open", "labels": ["needs decision"], "body": None},
    ],
)
def test_autopilot_goes_on_while_an_issue_waits_on_no_person(
    stop: Callable[..., dict[str, Any]],
    on: Callable[..., None],
    github: Callable[..., None],
    scratch: Path,
    blocker: dict[str, Any],
) -> None:
    on()
    github([issue(7)], blocked={"7": [{"number": 9, **blocker}]})
    assert (
        ("has work left: #7." in stop()["reason"], autopilot.load(scratch) is None)
        == (True, False)
    )


def test_a_failure_is_tried_again(
    stop: Callable[..., dict[str, Any]],
    working: Callable[..., None],
    waits: list[float],
) -> None:
    working(listed=[issue(7)], failures=2)
    reason = stop()["reason"]
    assert ("has work left: #7." in reason, [wait for wait in waits if wait >= 1]) == (
        True, [2, 4]
    )


@pytest.mark.parametrize(("answers", "expected"), [
    ({"failures": 99}, "failed after 6 tries; the last failed with gh issue list: no network."),
    ({"listed": '"text"'}, "which is not a list of issues"),
    ({"listed": "§6.18"}, "JSONDecodeError"),
])
def test_a_failure_that_lasts_ends_the_turn_and_is_reported(
    stop: Callable[..., dict[str, Any]],
    working: Callable[..., None],
    answers: dict[str, Any],
    expected: str,
) -> None:
    working(**answers)
    assert expected in stop()["systemMessage"]


def test_work_that_names_no_issue_is_a_failure(
    stop: Callable[..., dict[str, Any]], on: Callable[..., None], github: Callable[..., None]
) -> None:
    on("bysubclause")
    github("§6.18")
    assert "the work-left item '§6.18' names no issue number" in stop()["systemMessage"]


ISSUES = [
    issue(1, "§6.18 a", "memories", "§6"),
    issue(2, "§6.3 b", "memories", "§6"),
    issue(3, "Reconcile deltahdl", "memories", "§6"),
    issue(4, "A tool", "memories"),
    issue(5, "Annex A.10 c", "memories", "Annex A"),
    issue(6, "§5.1 d", "memories", "§5"),
    issue(7, "Other", "memories", "dead code"),
]


def test_a_label_is_listed_bare_issues_first_then_by_clause(
    jq: Callable[[str, list[dict[str, Any]]], str],
) -> None:
    assert [
        found["number"]
        for found in json.loads(jq(autopilot.LABEL_JQ.replace("{L}", "memories"), ISSUES))
    ] == [4, 6, 3, 2, 1, 5, 7]


@pytest.mark.parametrize(
    ("unlabelled", "numbers"), [([issue(9), issue(8)], [8, 9]), ([], [])]
)
def test_only_the_issues_without_a_label_are_listed(
    autopilot_command: Callable[..., str],
    scratch: Path,
    jq: Callable[[str, list[dict[str, Any]]], str],
    unlabelled: list[dict[str, Any]],
    numbers: list[int],
) -> None:
    autopilot_command("start", "--form", "bynolabel")
    program = (autopilot.load(scratch) or {})["list_command"][-1]
    assert [
        found["number"] for found in json.loads(jq(program, [*unlabelled, *ISSUES]))
    ] == numbers


def test_a_floor_leaves_out_the_issues_at_or_below_it(
    jq: Callable[[str, list[dict[str, Any]]], str],
) -> None:
    assert [
        found["number"] for found in json.loads(jq(autopilot.FLOOR_JQ.replace("{X}", "4"), ISSUES))
    ] == [6, 5, 7]


@pytest.mark.parametrize(
    ("issues", "label", "numbers"),
    [
        ([issue(1), issue(2, "a", "IEEE 1800-2023", "§5")], None, [1]),
        (
            [
                issue(1, "a", "IEEE 1800-2023", "§11"),
                issue(2, "a", "IEEE 1800-2023", "§6"),
                issue(3, "a", "IEEE 1800.2-2020", "§5"),
            ],
            "§6",
            [2],
        ),
        (
            [
                issue(1, "a", "IEEE 1800-2023", "Annex B"),
                issue(2, "a", "IEEE 1800-2023", "Annex A"),
            ],
            "Annex A",
            [2],
        ),
    ],
)
def test_a_clause_is_listed_with_its_issues(
    jq: Callable[[str, list[dict[str, Any]]], str],
    issues: list[dict[str, Any]],
    label: str | None,
    numbers: list[int],
) -> None:
    found = json.loads(jq(autopilot.CLAUSE_JQ, issues))
    assert (found["label"], [entry["number"] for entry in found["issues"]]) == (label, numbers)


def test_no_clause_is_listed_when_none_is_labelled(
    jq: Callable[[str, list[dict[str, Any]]], str],
) -> None:
    assert json.loads(jq(autopilot.CLAUSE_JQ, [issue(1, "a", "memories")])) is None


def test_the_lowest_clause_is_listed_by_its_subclauses(
    jq: Callable[[str, list[dict[str, Any]]], str],
) -> None:
    issues = [
        issue(number, f"Satisfy IEEE 1800-2023 §{clause}")
        for number, clause in ((1, "6.10"), (2, "6.9"), (3, "11.4"))
    ]
    assert jq(autopilot.SUBCLAUSE_JQ, [*issues, issue(4, "§5.1 d")]).splitlines() == [
        "§6.9 #2",
        "§6.10 #1",
    ]
