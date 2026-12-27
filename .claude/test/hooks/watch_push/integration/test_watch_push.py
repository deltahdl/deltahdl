import fcntl
import itertools
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import watch_push

HOOK = "watch_push.py"
WORKFLOW = "some.yml"
FAILING = """
if "list" in sys.argv:
    print(json.dumps([{"databaseId": 7}]))
else:
    jobs = [{"name": "lint", "conclusion": "failure"}]
    print(json.dumps({"status": "completed", "conclusion": "failure", "jobs": jobs}))
"""


FAILING_EARLY = """
if "list" in sys.argv:
    print(json.dumps([{"databaseId": 7}]))
else:
    path = f"{sys.argv[0]}.asked"
    over = os.path.exists(path)
    open(path, "w").close()
    jobs = [{"name": "lint", "conclusion": "failure"}]
    print(json.dumps({"status": "completed" if over else "in_progress",
                      "conclusion": "failure" if over else "", "jobs": jobs}))
"""
PASSING = FAILING.replace("failure", "success")
STARTING_NONE = "print('[]')"
FAILING_LAST = """
if "list" in sys.argv:
    print(json.dumps([{"databaseId": 8 if SHA in sys.argv else 7}]))
else:
    ending = "failure" if "8" in sys.argv else "cancelled"
    jobs = [{"name": "lint", "conclusion": ending}]
    print(json.dumps({"status": "completed", "conclusion": ending, "jobs": jobs}))
"""
SUPERSEDING = """
import sys
print("VERDICT: RED" if sys.argv[1] == SHA else "VERDICT: SUPERSEDED")
sys.exit(1 if sys.argv[1] == SHA else 3)
"""
QUOTING = (
    "FAILED: a job\n"
    "    assert ['VERDICT: SUPERSEDED (runs 7)'] == ['VERDICT: RED (runs 7)']\n"
)
BROKEN_OFF = f"{QUOTING}{'    a line of its log\n' * 500}ERROR: it broke"


@pytest.fixture(name="failing")
def fixture_failing(repository: Path, program: Callable[[str, str], Path]) -> Path:
    program("gh", FAILING)
    return repository


@pytest.fixture(name="push")
def fixture_push(
    program: Callable[[str, str], Path], push_nothing: Callable[[], str]
) -> Callable[[], str]:
    program("gh", FAILING)
    return push_nothing


@pytest.fixture(name="noted")
def fixture_noted(
    failing: Path,
    push: Callable[[], str],
    exit_code: Callable[..., Any],
    program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> Callable[[str], list[bool]]:
    def run(later: str) -> list[bool]:
        note = failing / ".git/watched" / f"{WORKFLOW}.red"
        exit_code(HOOK, WORKFLOW)
        before = note.exists()
        push()
        program("gh", later)
        clock = itertools.count(0, 300)
        monkeypatch.setattr(time, "monotonic", lambda: next(clock))
        exit_code(HOOK, WORKFLOW)
        return [before, note.exists()]

    return run


@pytest.fixture(name="watched")
def fixture_watched(
    failing: Path,
    exit_code: Callable[..., Any],
    program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> Callable[[str], tuple[str, list[bool]]]:
    def run(workflow: str) -> tuple[str, list[bool]]:
        noted: list[bool] = []

        def pause(seconds: float) -> None:
            if seconds == watch_push.POLL_SECONDS:
                noted.append((failing / f".git/watched/{workflow}.red").exists())

        monkeypatch.setattr(time, "sleep", pause)
        program("gh", FAILING_EARLY)
        return str(exit_code(HOOK, workflow)), noted

    return run


@pytest.fixture(name="judged")
def fixture_judged(repository: Path, exit_code: Callable[..., Any]) -> Callable[..., str]:
    def judge(printed: str, code: int = 1) -> str:
        script = repository / ".claude/scripts/judge_run.py"
        script.parent.mkdir(parents=True, exist_ok=True)
        script.write_text(f"print({printed!r})\nraise SystemExit({code})\n")
        return str(exit_code(HOOK, "judge"))

    return judge


@pytest.mark.usefixtures("failing")
def test_a_failed_job_of_the_last_push_is_told_once(exit_code: Callable[..., Any]) -> None:
    told = [str(exit_code(HOOK, WORKFLOW)) for _ in range(2)]
    assert ["lint: failure" in said for said in told] == [True, False]


@pytest.mark.parametrize(("workflow", "polls"), [("deltahdl.yml", 1), (WORKFLOW, 0)])
def test_a_failed_job_of_deltahdl_yml_is_noted_at_once_and_told_when_its_run_has_ended(
    failing: Path, watched: Callable[[str], tuple[str, list[bool]]], workflow: str, polls: int
) -> None:
    told, noted = watched(workflow)
    kept = (failing / f".git/watched/{workflow}.red").exists()
    assert ("lint: failure" in told, noted, kept) == (True, [True] * polls, True)


@pytest.mark.usefixtures("repository")
def test_a_run_that_passes_is_not_told(
    exit_code: Callable[..., Any], program: Callable[[str, str], Path]
) -> None:
    program("gh", PASSING)
    assert exit_code(HOOK, WORKFLOW) is None


def test_the_next_push_is_watched_as_well(
    push: Callable[[], str], exit_code: Callable[..., Any]
) -> None:
    exit_code(HOOK, WORKFLOW)
    sha = push()
    assert f"for the push of {sha} has failed jobs" in exit_code(HOOK, WORKFLOW)


@pytest.mark.parametrize(("later", "kept"), [(PASSING, False), (STARTING_NONE, True)])
def test_what_failed_is_forgotten_once_a_later_push_starts_a_run(
    noted: Callable[[str], list[bool]], later: str, kept: bool
) -> None:
    assert noted(later) == [True, kept]


def test_the_push_judged_next_is_the_oldest_one_after_the_last_judged(
    repository: Path, push_nothing: Callable[[], str], git: Callable[..., str]
) -> None:
    first = git(repository, "rev-parse", "HEAD").strip()
    found = [watch_push.next_judged(repository)]
    mark = repository / ".git/watched/judge"
    mark.parent.mkdir()
    second, third = push_nothing(), push_nothing()
    for sha in (first, second, third):
        mark.write_text(sha)
        found.append(watch_push.next_judged(repository))
    assert found == [first, second, third, None]


@pytest.mark.usefixtures("failing")
def test_an_agent_starts_no_watch(run_hook: Callable[..., str]) -> None:
    assert run_hook(HOOK, {"agent_id": "a1"}, WORKFLOW) == ""


def test_a_push_whose_watch_was_killed_is_watched_before_the_newer_ones(
    push: Callable[[], str], exit_code: Callable[..., Any]
) -> None:
    exit_code(HOOK, WORKFLOW)
    pushed = [push(), push()]
    told = [str(exit_code(HOOK, WORKFLOW)) for _ in range(3)]
    assert [[sha in said for sha in pushed] for said in told] == [
        [True, False], [False, True], [False, False]
    ]


def test_a_watch_goes_on_from_a_push_that_a_later_one_cancelled(
    push: Callable[[], str],
    exit_code: Callable[..., Any],
    program: Callable[[str, str], Path],
) -> None:
    exit_code(HOOK, WORKFLOW)
    push()
    last = push()
    program("gh", f"SHA = {last!r}\n{FAILING_LAST}")
    assert f"for the push of {last} has failed jobs" in exit_code(HOOK, WORKFLOW)


@pytest.mark.parametrize("end", ["VERDICT: RED (runs 7)\nNext: mend it", "ERROR: it broke"])
def test_a_log_that_quotes_a_superseded_verdict_silences_nothing(
    judged: Callable[..., str], push: Callable[[], str], end: str
) -> None:
    judged("VERDICT: CLEAN")
    older = push()
    push()
    said = judged(f"{QUOTING}{end}")
    assert (f"for the push of {older}." in said, said.endswith(f"\n{end}\n")) == (True, True)


def test_the_judge_goes_on_from_a_push_that_a_later_one_cancelled(
    judged: Callable[..., str],
    repository: Path,
    push: Callable[[], str],
    exit_code: Callable[..., Any],
) -> None:
    judged("VERDICT: CLEAN")
    push()
    last = push()
    script = repository / ".claude/scripts/judge_run.py"
    script.write_text(f"SHA = {last!r}\n{SUPERSEDING}")
    assert f"for the push of {last}." in exit_code(HOOK, "judge")


def test_with_no_mark_the_newest_push_alone_is_watched(
    push: Callable[[], str], exit_code: Callable[..., Any]
) -> None:
    sha = push()
    told = [str(exit_code(HOOK, WORKFLOW)) for _ in range(2)]
    assert [f"for the push of {sha} has" in said for said in told] == [True, False]


def test_a_commit_that_was_fetched_is_not_watched(
    failing: Path, git: Callable[..., str], exit_code: Callable[..., Any]
) -> None:
    exit_code(HOOK, WORKFLOW)
    git(failing, "commit", "--quiet", "--allow-empty", "--message", "Change nothing")
    git(failing, "update-ref", "-m", "fetch: fast-forward", "refs/remotes/origin/main", "HEAD")
    assert exit_code(HOOK, WORKFLOW) is None


def test_a_push_already_being_watched_is_not_watched_twice(
    failing: Path, exit_code: Callable[..., Any]
) -> None:
    mark = failing / ".git/watched" / WORKFLOW
    mark.parent.mkdir()
    with mark.open("w") as held:
        fcntl.flock(held, fcntl.LOCK_EX)
        assert exit_code(HOOK, WORKFLOW) is None


@pytest.mark.usefixtures("repository")
def test_a_watch_that_cannot_ask_github_ends_in_an_error(
    exit_code: Callable[..., Any],
    program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    program("gh", "sys.exit('no network')")
    monkeypatch.setattr(time, "sleep", lambda _: None)
    with pytest.raises(RuntimeError, match="failed 4 times, the last with exit status 1: no net"):
        exit_code(HOOK, WORKFLOW)


@pytest.mark.parametrize(
    ("printed", "code", "shown"),
    [
        ("A gap\nVERDICT: RED\nNext: mend it", 1, "VERDICT: RED\nNext: mend it\n"),
        (f"{QUOTING}VERDICT: RED\nNext: mend it", 1, "VERDICT: RED\nNext: mend it\n"),
        ("VERDICT: SUPERSEDED (runs 7)", 3, "VERDICT: SUPERSEDED (runs 7)\n"),
        ("ERROR: it broke", 1, "ERROR: it broke\n"),
        (BROKEN_OFF, 1, f"{BROKEN_OFF}\n"[-8000:]),
    ],
)
def test_the_verdict_is_told_from_its_own_line_on_and_an_error_with_what_came_before_it(
    judged: Callable[..., str], printed: str, code: int, shown: str
) -> None:
    assert judged(printed, code).endswith(f"and this is its end:\n{shown}")
