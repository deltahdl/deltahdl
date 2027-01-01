import json
import time
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

import github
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
CUTTING = """
told = json.loads({told!r})
blockers = told["data"]["repository"]["issues"]["nodes"][0]["blockedBy"]
wanted = int(sys.argv[-1].partition("blockedBy(first: ")[2].partition(")")[0])
blockers["pageInfo"]["hasNextPage"] = len(blockers["nodes"]) > wanted
del blockers["nodes"][wanted:]
print(json.dumps(told))
"""
UNKNOWN = {"type": "NOT_FOUND", "message": "no issue has the number"}


def issue(
    *labels: str, state: str = "OPEN", by: tuple[dict[str, Any], ...] = ()
) -> dict[str, Any]:
    named = {"nodes": [{"name": label} for label in labels]}
    blockers = {"nodes": list(by), "pageInfo": {"hasNextPage": False}}
    return {"state": state, "labels": named, "blockedBy": blockers}


def blocker(number: int, *labels: str, state: str = "OPEN") -> dict[str, Any]:
    return {"number": number, **issue(*labels, state=state)}


def begun(number: int, *labels: str, by: tuple[dict[str, Any], ...] = ()) -> dict[str, Any]:
    return {"number": number, **issue("already started", *labels, by=by)}


def page(*nodes: dict[str, Any], after: str | None = None) -> dict[str, Any]:
    return {"nodes": list(nodes), "pageInfo": {"hasNextPage": bool(after), "endCursor": after}}


def said(repository: dict[str, Any] | None, *errors: dict[str, str]) -> str:
    return json.dumps({"data": {"repository": repository}, "errors": list(errors)})


@pytest.fixture(name="server")
def fixture_server(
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
    server: SimpleNamespace, repository: Path, git: Callable[..., str]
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
        committed=lambda: started_issues.committed(repository),
        about_hooks=lambda: started_issues.about_hooks(repository, frozenset(["later"])),
        unlabelled=lambda: started_issues.unlabelled(repository, frozenset(["later"])),
        **vars(server),
    )


def test_an_open_issue_with_the_label_is_started_though_no_commit_names_it(
    tracker: SimpleNamespace
) -> None:
    tracker.answer(said({"issues": page(begun(5), begun(6, "§7"))}))
    assert tracker.started() == ({"5": None, "6": None}, ("5", "6"))


def test_an_issue_that_only_a_pushed_commit_names_is_not_started(tracker: SimpleNamespace) -> None:
    tracker.push(5)
    tracker.answer(said({"i5": issue(), "issues": page()}))
    assert tracker.started() == ({}, ())


@pytest.mark.parametrize(
    ("answer", "left", "names"),
    [
        (begun(5, "needs decision"), {}, ()),
        (begun(5, "later"), {}, ()),
        (begun(5, by=(blocker(8),)), {"8": "5"}, ("5", "8")),
        (begun(5, by=(blocker(8, state="CLOSED"),)), {"5": None}, ("5",)),
        (begun(5, by=(blocker(8, "needs decision"),)), {}, ()),
    ],
)
def test_a_started_issue_is_let_go_when_left_to_a_person_and_gives_way_to_what_blocks_it(
    tracker: SimpleNamespace, answer: dict[str, Any], left: dict[str, str | None],
    names: tuple[str, ...],
) -> None:
    tracker.answer(said({"issues": page(answer)}))
    assert tracker.started() == (left, names)


def test_an_open_blocker_counts_however_many_closed_ones_stand_before_it(
    tracker: SimpleNamespace, program: Callable[[str, str], Path]
) -> None:
    closed = tuple(blocker(number, state="CLOSED") for number in range(10, 58))
    answer = begun(5, by=(*closed, blocker(58), blocker(59)))
    program("gh", CUTTING.format(told=said({"issues": page(answer)})))
    assert tracker.started() == ({"58": "5", "59": "5"}, ("5", "58", "59"))


def test_more_blockers_than_one_answer_carries_are_an_error(
    tracker: SimpleNamespace, program: Callable[[str, str], Path]
) -> None:
    answer = begun(5, by=tuple(blocker(number, state="CLOSED") for number in range(10, 61)))
    program("gh", CUTTING.format(told=said({"issues": page(answer)})))
    with pytest.raises(github.Unanswered, match="more than 50 blockers of an issue"):
        tracker.started()


def test_the_issues_that_commits_name_are_told_whether_or_not_they_are_pushed(
    tracker: SimpleNamespace
) -> None:
    tracker.push(5, 6)
    tracker.name(7)
    assert tracker.committed() == {"5", "6", "7"}


def test_commits_are_read_from_the_one_the_rule_began_at(
    tracker: SimpleNamespace, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(started_issues, "BEGAN", tracker.name(5))
    tracker.name(6)
    assert tracker.committed() == {"6"}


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


@pytest.mark.parametrize(
    ("question", "label"), [("about_hooks", "hooks"), ("started", "already started")]
)
def test_the_open_issues_with_the_label_are_asked_for(
    tracker: SimpleNamespace, question: str, label: str
) -> None:
    tracker.answer(said({"issues": page()}))
    getattr(tracker, question)()
    assert f'issues(labels: ["{label}"], states: OPEN,' in tracker.asked()[0]


def test_every_page_of_the_issues_with_a_label_is_read(
    tracker: SimpleNamespace, program: Callable[[str, str], Path]
) -> None:
    first, last = said({"issues": page(blocker(7), after="p1")}), said({"issues": page(blocker(9))})
    program("gh", f"print({last!r} if 'after: \"p1\"' in sys.argv[-1] else {first!r})")
    assert tracker.about_hooks() == ["7", "9"]


@pytest.mark.parametrize(
    ("told", "left"),
    [
        ({"i7": issue(), "i9": issue()}, ["7", "9"]),
        ({"i7": issue(by=(blocker(8),)), "i9": issue()}, ["8", "9"]),
        ({"i7": issue(by=(blocker(8), blocker(6))), "i9": issue()}, ["8", "6", "9"]),
        ({"i7": issue(by=(blocker(9),)), "i9": issue()}, ["9"]),
        ({"i7": issue(by=(blocker(8, state="CLOSED"),)), "i9": issue()}, ["7", "9"]),
        ({"i7": issue(by=(blocker(8, "needs decision"),)), "i9": issue()}, ["9"]),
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
    with pytest.raises(github.Unanswered, match="GitHub did not say"):
        tracker.unlabelled()


def test_the_issues_without_a_label_are_asked_for_again_after_a_failure(
    tracker: SimpleNamespace,
) -> None:
    tracker.answer("[]", failures=2)
    assert (tracker.unlabelled(), tracker.waits) == ([], [1, 2])


def test_a_failed_question_is_asked_again(tracker: SimpleNamespace) -> None:
    tracker.answer(said({"issues": page(begun(5))}), failures=2)
    names = tracker.started().names
    assert (names, [wait for wait in tracker.waits if wait >= 1]) == (("5",), [1, 2])


@pytest.mark.parametrize(
    ("printed", "code"),
    [
        ("", 1),
        ("no JSON", 0),
        (said(None, UNKNOWN), 1),
        (said({"issues": None}, {"type": "RATE_LIMITED", "message": "wait"}), 1),
    ],
)
def test_no_answer_from_github_is_an_error(
    tracker: SimpleNamespace, printed: str, code: int
) -> None:
    tracker.answer(printed, code)
    with pytest.raises(github.Unanswered, match="3 tries, the last ending in"):
        tracker.started()


def test_every_issue_left_is_listed_when_asked_for(
    tracker: SimpleNamespace,
    run_hook: Callable[..., str],
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    tracker.answer(said({"issues": page(begun(5), begun(6, by=(blocker(8),)))}))
    monkeypatch.chdir(repository)
    assert run_hook("started_issues.py", {}).splitlines() == [
        "#5 is labelled 'already started'",
        "#8 blocks #6",
        "2 to finish before anything new is started",
    ]
