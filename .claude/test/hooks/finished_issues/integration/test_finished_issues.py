import json
import time
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

import finished_issues
import rules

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
TESTS = """
TEST(Area, Passes) {}
TEST_F(Area, DISABLED_Waits) {}
TEST(
    DISABLED_Whole, Suite) {}
TEST_P(Form, Runs) {}
TEST_P(Other, Runs) {}
INSTANTIATE_TEST_SUITE_P(DISABLED_Every, Form,
INSTANTIATE_TEST_SUITE_P(Each, Other,
"""


def said(repository: dict[str, Any] | None, *errors: dict[str, str]) -> str:
    return json.dumps({"data": {"repository": repository}, "errors": list(errors)})


def opened(state: str = "OPEN", body: str = "A problem.", label: str = "§7") -> dict[str, Any]:
    return {"state": state, "body": body, "labels": {"nodes": [{"name": label}]}}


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


@pytest.fixture(name="problems")
def fixture_problems(repository: Path) -> Callable[..., list[str]]:
    def find(sha: str) -> list[str]:
        mark = repository / ".git" / finished_issues.MARK
        gaps = ["delta::(anonymous namespace)::Find"]
        return finished_issues.problems(repository, mark, sha, frozenset(), gaps)

    return find


def test_each_open_issue_is_told_with_the_last_commit_that_names_it(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    problems: Callable[..., list[str]],
) -> None:
    first, last = name_issue(5, 6, 7), name_issue(5)
    github.answer(said({"i5": opened(), "i6": opened(), "i7": opened("CLOSED")}))
    assert problems(last) == [
        f"{rules.SETTLE_RULES} The 2 left: #5 ({last[:9]}), #6 ({first[:9]})."
    ]


def test_an_issue_named_before_the_last_settled_commit_is_not_asked_about(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    problems: Callable[..., list[str]],
) -> None:
    settled = name_issue(5)
    github.answer(said({"i5": opened("CLOSED")}))
    problems(settled)
    last = name_issue(6)
    github.answer(said({"i6": opened()}))
    problems(last)
    assert [("i5:" in query, "i6:" in query) for query in github.asked()] == [(False, True)]


def test_github_is_not_asked_again_once_every_issue_is_settled(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    problems: Callable[..., list[str]],
) -> None:
    sha = name_issue(5)
    github.answer(said({"i5": opened("CLOSED")}))
    assert ([problems(sha), problems(sha)], len(github.asked())) == ([[], []], 1)


def test_commits_that_name_no_issue_are_settled_without_github(
    github: SimpleNamespace, name_issue: Callable[..., str], problems: Callable[..., list[str]]
) -> None:
    assert (problems(name_issue()), github.asked()) == ([], [])


def test_without_a_mark_the_issues_are_counted_from_the_commit_the_rule_began_at(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    problems: Callable[..., list[str]],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(finished_issues, "BEGAN", name_issue(5))
    last = name_issue(6)
    github.answer(said({"i6": opened()}))
    assert problems(last)[0].endswith(f" The 1 left: #6 ({last[:9]}).")


def test_a_number_github_knows_no_issue_by_holds_nothing(
    github: SimpleNamespace, name_issue: Callable[..., str], problems: Callable[..., list[str]]
) -> None:
    github.answer(said({"i5": None}, UNKNOWN), code=1)
    assert problems(name_issue(5)) == []


def test_a_failed_question_is_asked_again(
    github: SimpleNamespace, name_issue: Callable[..., str], problems: Callable[..., list[str]]
) -> None:
    github.answer(said({"i5": opened("CLOSED")}), failures=2)
    told = problems(name_issue(5))
    assert (told, [wait for wait in github.waits if wait >= 1]) == ([], [1, 2])


@pytest.mark.parametrize(
    ("printed", "code"),
    [
        ("", 1),
        ("no JSON", 0),
        (said(None, UNKNOWN), 1),
        (said({"i5": None}, {"type": "RATE_LIMITED", "message": "wait"}), 1),
    ],
)
def test_the_batch_waits_when_github_does_not_answer(
    github: SimpleNamespace,
    name_issue: Callable[..., str],
    problems: Callable[..., list[str]],
    printed: str,
    code: int,
) -> None:
    github.answer(printed, code)
    told = problems(name_issue(5))[0]
    assert (told.startswith("GitHub did not say"), "3 tries, the last ending in" in told) == (
        True, True
    )


@pytest.fixture(name="push_tests")
def fixture_push_tests(
    repository: Path, git: Callable[..., str], name_issue: Callable[..., str]
) -> Callable[..., str]:
    def push(*numbers: int) -> str:
        (repository / "test/src/unit/test_main.cpp").write_text(TESTS)
        git(repository, "add", "--all")
        return name_issue(*numbers)

    return push


@pytest.mark.parametrize(
    ("body", "label"),
    [
        ("`Area.DISABLED_Waits`", "§7"),
        ("`DISABLED_Whole.Suite`", "§7"),
        ("`DISABLED_Every/Form`", "§7"),
        ("`delta::(anonymous namespace)::Find(int)`", "assert-coverage-unit-tests"),
    ],
)
def test_an_issue_the_run_shows_unsolved_is_left_open_with_nothing_more_to_say(
    github: SimpleNamespace,
    push_tests: Callable[..., str],
    problems: Callable[..., list[str]],
    body: str,
    label: str,
) -> None:
    github.answer(said({"i5": opened("OPEN", body, label)}))
    assert problems(push_tests(5)) == []


def test_the_issues_the_run_shows_nothing_against_are_named_to_be_taken_first(
    github: SimpleNamespace, push_tests: Callable[..., str], problems: Callable[..., list[str]]
) -> None:
    bodies = {"i5": "`Area.Passes`", "i6": "`Form.Runs`", "i7": "`Other.Runs`", "i8": "A problem."}
    github.answer(said({key: opened("OPEN", body) for key, body in bodies.items()}))
    told = problems(push_tests(5, 6, 7, 8))[0]
    assert told.partition(" The 4 left: ")[2].partition(finished_issues.FIRST)[2] == ": #5, #7."


def test_no_issue_is_named_to_be_taken_first_when_none_looks_solved(
    github: SimpleNamespace, push_tests: Callable[..., str], problems: Callable[..., list[str]]
) -> None:
    github.answer(said({"i5": opened()}))
    assert finished_issues.FIRST not in problems(push_tests(5))[0]


def test_a_tree_without_tests_shows_no_issue_unsolved(
    github: SimpleNamespace,
    repository: Path,
    git: Callable[..., str],
    name_issue: Callable[..., str],
    problems: Callable[..., list[str]],
) -> None:
    git(repository, "rm", "--quiet", "-r", "test")
    github.answer(said({"i5": opened("OPEN", "`Area.DISABLED_Waits`")}))
    assert " The 1 left: #5 (" in problems(name_issue(5))[0]
