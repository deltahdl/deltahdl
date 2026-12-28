import json
import time
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

import started_issues

GH = """
path = {path!r}
told = json.load(open(path))
told["asked"].append(sys.argv[-1])
json.dump(told, open(path, "w"))
if len(told["asked"]) <= told["failures"]:
    sys.exit("no network")
print(told["printed"])
sys.exit(told["code"])
"""
UNKNOWN = {"type": "NOT_FOUND", "message": "no issue has the number"}


def issue(
    *labels: str, state: str = "OPEN", by: tuple[dict[str, Any], ...] = ()
) -> dict[str, Any]:
    named = {"nodes": [{"name": label} for label in labels]}
    return {"state": state, "labels": named, "blockedBy": {"nodes": list(by)}}


def blocker(number: int, *labels: str, state: str = "OPEN") -> dict[str, Any]:
    return {"number": number, **issue(*labels, state=state)}


def page(*nodes: dict[str, Any], after: str | None = None) -> dict[str, Any]:
    return {"nodes": list(nodes), "pageInfo": {"hasNextPage": bool(after), "endCursor": after}}


def said(repository: dict[str, Any] | None, *errors: dict[str, str]) -> str:
    return json.dumps({"data": {"repository": repository}, "errors": list(errors)})


@pytest.fixture(name="github")
def fixture_github(
    tmp_path: Path, program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch
) -> SimpleNamespace:
    path, waits = tmp_path / "github.json", list[float]()
    monkeypatch.setattr(time, "sleep", waits.append)
    program("gh", GH.format(path=str(path)))

    def answer(printed: str, code: int = 0, failures: int = 0) -> None:
        path.write_text(
            json.dumps({"printed": printed, "code": code, "failures": failures, "asked": []})
        )

    answer("")
    return SimpleNamespace(
        answer=answer, waits=waits, asked=lambda: json.loads(path.read_text())["asked"]
    )


@pytest.fixture(name="tracker")
def fixture_tracker(
    github: SimpleNamespace, repository: Path, git: Callable[..., str]
) -> SimpleNamespace:
    def name(*numbers: int) -> str:
        lines = "\n".join(f"Refs #{number}" for number in numbers)
        git(repository, "commit", "--quiet", "--allow-empty", "--message", f"Change it\n\n{lines}")
        return git(repository, "rev-parse", "HEAD").strip()

    def push(*numbers: int) -> str:
        sha = name(*numbers)
        git(repository, "push", "--quiet", "origin", "main")
        return sha

    return SimpleNamespace(
        name=name,
        push=push,
        started=lambda: started_issues.started(repository, frozenset(["later"])),
        about_hooks=lambda: started_issues.about_hooks(repository, frozenset(["later"])),
        labelled=lambda label: started_issues.labelled(repository, label, frozenset(["later"])),
        unlabelled=lambda: started_issues.unlabelled(repository, frozenset(["later"])),
        **vars(github),
    )


def test_an_issue_is_to_be_finished_once_a_pushed_commit_names_it(
    tracker: SimpleNamespace
) -> None:
    first, further = tracker.push(5, 6), tracker.name(6)
    tracker.answer(said({"i5": issue(), "i6": issue()}))
    assert tracker.started() == ({"5": first, "6": further}, ("5", "6"))


def test_the_issues_of_a_push_being_made_hold_nothing_yet(tracker: SimpleNamespace) -> None:
    tracker.name(5)
    tracker.name(6)
    tracker.answer(said({"i5": issue(), "i6": issue()}))
    assert tracker.started() == ({}, ("5", "6"))


@pytest.mark.parametrize(
    ("answer", "left", "names"),
    [
        (issue("§7"), ["5"], ("5",)),
        (issue(state="CLOSED"), [], ()),
        (issue("§7", "needs decision"), [], ()),
        (issue("later"), [], ()),
        (issue(by=(blocker(8),)), ["8"], ("5", "8")),
        (issue(by=(blocker(8, state="CLOSED"),)), ["5"], ("5",)),
        (issue(by=(blocker(8, "needs decision"),)), [], ()),
    ],
)
def test_an_issue_is_let_go_only_when_closed_or_left_to_a_person(
    tracker: SimpleNamespace, answer: dict[str, Any], left: list[str], names: tuple[str, ...]
) -> None:
    tracker.push(5)
    tracker.answer(said({"i5": answer}))
    told = tracker.started()
    assert (list(told.left), told.names) == (left, names)


def test_an_issue_that_blocks_a_started_one_is_finished_first(tracker: SimpleNamespace) -> None:
    tracker.push(5)
    last = tracker.name(8)
    tracker.answer(said({"i5": issue(by=(blocker(8),)), "i8": issue()}))
    assert tracker.started() == ({"8": last}, ("5", "8"))


def test_a_blocked_issue_of_a_push_being_made_holds_nothing_yet(tracker: SimpleNamespace) -> None:
    tracker.name(5)
    tracker.answer(said({"i5": issue(by=(blocker(8),))}))
    assert tracker.started() == ({}, ("5", "8"))


def test_the_issue_left_longest_is_told_first(tracker: SimpleNamespace) -> None:
    for number in (5, 6):
        tracker.name(number)
    tracker.push(5)
    tracker.answer(said({"i6": issue(), "i5": issue()}))
    tracker.started()
    assert tracker.asked()[0].index("i6:") < tracker.asked()[0].index("i5:")


def test_a_closed_issue_is_asked_about_again_only_after_a_further_commit(
    tracker: SimpleNamespace
) -> None:
    tracker.name(5)
    tracker.answer(said({"i5": issue(state="CLOSED")}))
    asked = []
    for further in (False, False, True):
        if further:
            tracker.name(5)
        tracker.started()
        asked.append(len(tracker.asked()))
    assert asked == [1, 1, 2]


def test_commits_that_name_no_issue_ask_github_nothing(tracker: SimpleNamespace) -> None:
    tracker.name()
    assert (tracker.started(), tracker.asked()) == (({}, ()), [])


def test_issues_are_counted_from_the_commit_the_rule_began_at(
    tracker: SimpleNamespace, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(started_issues, "BEGAN", tracker.name(5))
    tracker.name(6)
    tracker.answer(said({"i6": issue()}))
    assert tracker.started().names == ("6",)


@pytest.mark.parametrize(
    ("answer", "left"),
    [
        (blocker(7, "hooks"), ["7", "9"]),
        (blocker(7, "hooks", "needs decision"), ["9"]),
        (blocker(7, "hooks", "later"), ["9"]),
        ({**issue("hooks", by=(blocker(8),)), "number": 7}, ["9"]),
        ({**issue("hooks", by=(blocker(8, state="CLOSED"),)), "number": 7}, ["7", "9"]),
    ],
)
def test_an_issue_about_the_hooks_counts_though_no_commit_names_it(
    tracker: SimpleNamespace, answer: dict[str, Any], left: list[str]
) -> None:
    tracker.answer(said({"issues": page(answer, blocker(9, "hooks"))}))
    assert tracker.about_hooks() == left


def test_the_open_issues_with_the_hooks_label_are_asked_for(tracker: SimpleNamespace) -> None:
    tracker.answer(said({"issues": page()}))
    asked = 'issues(labels: ["hooks"], states: OPEN,'
    assert (tracker.about_hooks(), asked in tracker.asked()[0]) == ([], True)


WORKED = [
    (blocker(7), ["7", "9"]),
    (blocker(7, "needs decision"), ["9"]),
    (blocker(7, "later"), ["9"]),
    ({**issue(by=(blocker(8), blocker(6))), "number": 7}, ["8", "6", "9"]),
    ({**issue(by=(blocker(9),)), "number": 7}, ["9"]),
    ({**issue(by=(blocker(8, "needs decision"),)), "number": 7}, ["9"]),
    ({**issue(by=(blocker(8, state="CLOSED"),)), "number": 7}, ["7", "9"]),
]


@pytest.mark.parametrize(("answer", "left"), WORKED)
def test_an_issue_with_a_label_is_worked_unless_it_waits_for_a_person_or_another(
    tracker: SimpleNamespace, answer: dict[str, Any], left: list[str]
) -> None:
    tracker.answer(said({"issues": page(answer, blocker(9))}))
    asked = 'issues(labels: ["gaps"], states: OPEN,'
    assert (tracker.labelled("gaps"), asked in tracker.asked()[0]) == (left, True)


def test_every_page_of_the_issues_with_a_label_is_read(
    tracker: SimpleNamespace, program: Callable[[str, str], Path]
) -> None:
    first, last = said({"issues": page(blocker(7), after="p1")}), said({"issues": page(blocker(9))})
    program("gh", f"print({last!r} if 'after: \"p1\"' in sys.argv[-1] else {first!r})")
    assert tracker.labelled("gaps") == ["7", "9"]


@pytest.mark.parametrize(
    ("told", "left"),
    [
        ({"i7": issue(), "i9": issue()}, ["7", "9"]),
        ({"i7": issue(by=(blocker(8),)), "i9": issue()}, ["8", "9"]),
        ({"i7": issue(by=(blocker(8, "later"),)), "i9": issue()}, ["9"]),
        ({"i7": issue(state="CLOSED"), "i9": issue()}, ["9"]),
        ({"i7": issue("hooks"), "i9": issue()}, ["9"]),
        ({"i7": None, "i9": issue()}, ["9"]),
    ],
)
def test_an_issue_without_a_label_is_looked_at_as_it_stands_now(
    tracker: SimpleNamespace, program: Callable[[str, str], Path],
    told: dict[str, Any], left: list[str],
) -> None:
    errors = [UNKNOWN] if None in told.values() else []
    listed = json.dumps([{"number": 7}, {"number": 9}])
    searched = "sys.argv[1:3] == ['issue', 'list'] and 'no:label' in sys.argv"
    program("gh", f"print({listed!r} if {searched} else {said(told, *errors)!r})")
    assert tracker.unlabelled() == left


def test_nothing_more_is_asked_where_every_issue_has_a_label(tracker: SimpleNamespace) -> None:
    tracker.answer("[]")
    assert (tracker.unlabelled(), len(tracker.asked())) == ([], 1)


@pytest.mark.parametrize(("printed", "code"), [("", 1), ("", 0), ("[]", 1), ("no list", 0)])
def test_no_list_of_the_issues_without_a_label_is_an_error(
    tracker: SimpleNamespace, printed: str, code: int
) -> None:
    tracker.answer(printed, code=code)
    with pytest.raises(started_issues.Unanswered, match="GitHub did not say"):
        tracker.unlabelled()


def test_the_issues_without_a_label_are_asked_for_again_after_a_failure(
    tracker: SimpleNamespace,
) -> None:
    tracker.answer("[]", failures=2)
    assert (tracker.unlabelled(), tracker.waits) == ([], [1, 2])


def test_a_number_github_knows_no_issue_by_holds_nothing(tracker: SimpleNamespace) -> None:
    tracker.name(5)
    tracker.answer(said({"i5": None}, UNKNOWN), code=1)
    assert tracker.started() == ({}, ())


def test_a_failed_question_is_asked_again(tracker: SimpleNamespace) -> None:
    tracker.name(5)
    tracker.answer(said({"i5": issue()}), failures=2)
    names = tracker.started().names
    assert (names, [wait for wait in tracker.waits if wait >= 1]) == (("5",), [1, 2])


@pytest.mark.parametrize(
    ("printed", "code"),
    [
        ("", 1),
        ("no JSON", 0),
        (said(None, UNKNOWN), 1),
        (said({"i5": None}, {"type": "RATE_LIMITED", "message": "wait"}), 1),
    ],
)
def test_no_answer_from_github_is_an_error(
    tracker: SimpleNamespace, printed: str, code: int
) -> None:
    tracker.name(5)
    tracker.answer(printed, code)
    with pytest.raises(started_issues.Unanswered, match="3 tries, the last ending in"):
        tracker.started()


def test_every_issue_left_is_listed_when_asked_for(
    tracker: SimpleNamespace,
    run_hook: Callable[..., str],
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    sha = tracker.push(5, 6)
    tracker.answer(said({"i5": issue(), "i6": issue(by=(blocker(8),))}))
    monkeypatch.chdir(repository)
    assert run_hook("started_issues.py", {}).splitlines() == [
        f"#5 last named by {sha[:9]}",
        "#8 blocks a started issue",
        "2 to finish before anything new is started",
    ]
