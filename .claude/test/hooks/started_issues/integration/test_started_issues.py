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


@pytest.fixture(name="name_issue")
def fixture_name_issue(repository: Path, git: Callable[..., str]) -> Callable[..., str]:
    def commit(*numbers: int) -> str:
        lines = "\n".join(f"Refs #{number}" for number in numbers)
        git(repository, "commit", "--quiet", "--allow-empty", "--message", f"Change it\n\n{lines}")
        return git(repository, "rev-parse", "HEAD").strip()

    return commit


@pytest.fixture(name="passes")
def fixture_passes(repository: Path) -> Callable[[str], str]:
    def judge(sha: str) -> str:
        (repository / ".git/judge_run.json").write_text(json.dumps({"sha": sha, "green": sha}))
        return sha

    return judge


@pytest.fixture(name="started")
def fixture_started(repository: Path) -> Callable[[], started_issues.Started]:
    return lambda: started_issues.started(repository, frozenset(["later"]))


def test_an_issue_is_to_be_finished_once_a_passing_run_has_judged_its_last_commit(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    passes: Callable[[str], str],
    started: Callable[[], started_issues.Started],
) -> None:
    judged = passes(name_issue(5, 6))
    name_issue(6)
    github.answer(said({"i5": issue(), "i6": issue()}))
    assert started() == ({"5": judged}, ("5", "6"))


def test_before_a_run_has_passed_no_issue_holds_new_work(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    started: Callable[[], started_issues.Started],
) -> None:
    name_issue(5)
    github.answer(said({"i5": issue()}))
    assert started() == ({}, ("5",))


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
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    passes: Callable[[str], str],
    started: Callable[[], started_issues.Started],
    answer: dict[str, Any],
    left: list[str],
    names: tuple[str, ...],
) -> None:
    passes(name_issue(5))
    github.answer(said({"i5": answer}))
    told = started()
    assert (list(told.left), told.names) == (left, names)


@pytest.mark.parametrize("judged", [True, False])
def test_an_issue_that_blocks_another_waits_for_its_own_run(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    passes: Callable[[str], str],
    started: Callable[[], started_issues.Started],
    judged: bool,
) -> None:
    first, last = passes(name_issue(5)), name_issue(8)
    passes(last if judged else first)
    github.answer(said({"i5": issue(by=(blocker(8),)), "i8": issue()}))
    assert started().left == ({"8": last} if judged else {})


def test_a_blocked_issue_whose_own_commit_waits_for_a_run_holds_nothing(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    started: Callable[[], started_issues.Started],
) -> None:
    name_issue(5)
    github.answer(said({"i5": issue(by=(blocker(8),))}))
    assert started() == ({}, ("5", "8"))


def test_the_issue_left_longest_is_told_first(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    passes: Callable[[str], str],
    started: Callable[[], started_issues.Started],
) -> None:
    for number in (5, 6):
        name_issue(number)
    passes(name_issue(5))
    github.answer(said({"i6": issue(), "i5": issue()}))
    started()
    assert github.asked()[0].index("i6:") < github.asked()[0].index("i5:")


def test_a_closed_issue_is_asked_about_again_only_after_a_further_commit(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    started: Callable[[], started_issues.Started],
) -> None:
    name_issue(5)
    github.answer(said({"i5": issue(state="CLOSED")}))
    asked = []
    for further in (False, False, True):
        if further:
            name_issue(5)
        started()
        asked.append(len(github.asked()))
    assert asked == [1, 1, 2]


def test_commits_that_name_no_issue_ask_github_nothing(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    started: Callable[[], started_issues.Started],
) -> None:
    name_issue()
    assert (started(), github.asked()) == (({}, ()), [])


def test_issues_are_counted_from_the_commit_the_rule_began_at(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    started: Callable[[], started_issues.Started],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(started_issues, "BEGAN", name_issue(5))
    name_issue(6)
    github.answer(said({"i6": issue()}))
    assert started().names == ("6",)


def test_a_number_github_knows_no_issue_by_holds_nothing(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    started: Callable[[], started_issues.Started],
) -> None:
    name_issue(5)
    github.answer(said({"i5": None}, UNKNOWN), code=1)
    assert started() == ({}, ())


def test_a_failed_question_is_asked_again(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    started: Callable[[], started_issues.Started],
) -> None:
    name_issue(5)
    github.answer(said({"i5": issue()}), failures=2)
    assert (started().names, [wait for wait in github.waits if wait >= 1]) == (("5",), [1, 2])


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
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    started: Callable[[], started_issues.Started],
    printed: str,
    code: int,
) -> None:
    name_issue(5)
    github.answer(printed, code)
    with pytest.raises(started_issues.Unanswered, match="3 tries, the last ending in"):
        started()


def test_every_issue_left_is_listed_when_asked_for(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    passes: Callable[[str], str],
    run_hook: Callable[..., str],
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    sha = passes(name_issue(5, 6))
    github.answer(said({"i5": issue(), "i6": issue(by=(blocker(8),))}))
    monkeypatch.chdir(repository)
    assert run_hook("started_issues.py", {}).splitlines() == [
        f"#5 last named by {sha[:9]}",
        "#8 blocks a started issue",
        "2 to finish before anything new is started",
    ]
