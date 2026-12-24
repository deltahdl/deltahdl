import json
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import autopilot

GH = """
path = {path!r}
with open(path) as file:
    answers = json.load(file)
words = sys.argv[1:]
if words[:2] == ["issue", "list"]:
    print(answers["list"])
elif words[:2] == ["issue", "view"]:
    print(json.dumps(answers["view"][words[2]]))
else:
    print(json.dumps(answers["blocked"].get(words[1].split("/")[4], [])))
"""


RESEARCHED = "What is asked.\n\n## What each related clause gives\n\n- §6.18 says no more.\n"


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
    ) -> None:
        listed = listed if isinstance(listed, str) else json.dumps(listed)
        path.write_text(
            json.dumps({"list": listed, "view": view or {}, "blocked": blocked or {}})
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


def test_showing_says_when_autopilot_is_off(autopilot_command: Callable[..., str]) -> None:
    assert autopilot_command("show") == "autopilot is not on in this session\n"


@pytest.mark.parametrize(
    ("form", "listed", "left"),
    [
        ("bylabel", [], "none"),
        ("bylabel", [issue(7), issue(8)], "#7, #8"),
        ("byclause", "null", "none"),
        ("byclause", {"issues": [issue(7)]}, "#7"),
        ("bysubclause", "", "none"),
        ("bysubclause", "§6.18 #7\n", "§6.18 #7"),
    ],
)
def test_showing_names_the_work_left(
    autopilot_command: Callable[..., str],
    working: Callable[..., None],
    form: str,
    listed: Any,
    left: str,
) -> None:
    working(form, listed=listed)
    assert autopilot_command("show").endswith(f"\nwork left: {left}\n")


@pytest.mark.parametrize(
    ("shown", "left"),
    [
        ({"state": "OPEN", "labels": []}, "#7"),
        ({"state": "CLOSED", "labels": []}, "none"),
        ({"state": "OPEN", "labels": [{"name": "later"}]}, "none"),
    ],
)
def test_a_group_is_worked_until_each_issue_is_closed_or_skipped(
    autopilot_command: Callable[..., str],
    on: Callable[..., None],
    github: Callable[..., None],
    shown: dict[str, Any],
    left: str,
) -> None:
    on("byissue", group=[7])
    github(view={"7": shown})
    assert autopilot_command("show").endswith(f"\nwork left: {left}\n")


@pytest.mark.parametrize("label", ["needs decision", "later"])
def test_showing_says_when_all_that_is_left_waits_on_a_person(
    autopilot_command: Callable[..., str], working: Callable[..., None], label: str
) -> None:
    blocker = {"number": 9, "state": "open", "labels": [label], "body": RESEARCHED}
    working(listed=[issue(7)], blocked={"7": [blocker]})
    assert autopilot_command("show").endswith(
        "\nall of it waits on a person: #7 blocked by #9\n"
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
def test_an_issue_that_waits_on_no_person_is_only_named_as_left(
    autopilot_command: Callable[..., str],
    working: Callable[..., None],
    blocker: dict[str, Any],
) -> None:
    working(listed=[issue(7)], blocked={"7": [{"number": 9, **blocker}]})
    assert autopilot_command("show").endswith("\nwork left: #7\n")


@pytest.mark.parametrize(
    ("form", "listed", "said"),
    [
        ("bylabel", '"text"', "which is not a list of issues"),
        ("bylabel", "§6.18", "Expecting value"),
        ("bysubclause", "§6.18", "the work-left item '§6.18' names no issue number"),
    ],
)
def test_a_list_that_cannot_be_read_is_an_error(
    autopilot_command: Callable[..., str],
    working: Callable[..., None],
    form: str,
    listed: str,
    said: str,
) -> None:
    working(form, listed=listed)
    with pytest.raises(ValueError, match=said):
        autopilot_command("show")


def test_a_list_github_does_not_give_is_an_error(
    autopilot_command: Callable[..., str],
    on: Callable[..., None],
    program: Callable[[str, str], Path],
) -> None:
    on()
    program("gh", "sys.exit('no network')")
    with pytest.raises(subprocess.CalledProcessError):
        autopilot_command("show")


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
