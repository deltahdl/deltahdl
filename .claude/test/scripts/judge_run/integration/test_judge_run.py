import time
from collections.abc import Callable, Sequence
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

UNIT = "assert-coverage-unit-tests"
TESTS = "run-unit-tests-for-coverage"
IN_AREA = "##[error]line 8 of delta::Box::Area() const is reached by no unit test"
EXITED = "##[error]Process completed with exit code 100."
IN_SIZE = "##[error]line 4 of delta::Box::Size() const is reached by no unit test"


@pytest.fixture(name="judge")
def fixture_judge(
    run_script: Callable[..., SimpleNamespace], monkeypatch: pytest.MonkeyPatch
) -> Callable[..., SimpleNamespace]:
    waits: list[float] = []
    monkeypatch.setattr(time, "sleep", waits.append)

    def run(*arguments: str) -> SimpleNamespace:
        result = run_script("judge_run.py", *arguments)
        result.waited = sum(waits)
        result.verdict = [line for line in result.out if line.startswith("VERDICT")]
        return result

    return run


@pytest.fixture(name="judged")
def fixture_judged(
    judge: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    pushed: str,
    job: Callable[..., dict[str, Any]],
    ci_run: Callable[..., dict[str, Any]],
) -> Callable[..., SimpleNamespace]:
    def run(
        *jobs: Any,
        arguments: Sequence[str] = (),
        endings: Sequence[str | None] = ("success",),
        sha: str | None = pushed,
        before: dict[int, Any] | None = None,
        **served: Any,
    ) -> SimpleNamespace:
        listed = {**(before or {}), 7: jobs}
        github([[ci_run(conclusion=ending)] for ending in endings],
               {number: [job(*told) for told in each] for number, each in listed.items()}, **served)
        return judge(*([sha] if sha else []), *arguments)

    return run


@pytest.fixture(name="earlier")
def fixture_earlier(repository: Path, pushed: str, git: Callable[..., str]) -> list[dict[str, Any]]:
    parent = git(repository, "rev-parse", f"{pushed}~1").strip()
    return [
        {"databaseId": number, "headSha": parent, "conclusion": "failure"} for number in range(1, 6)
    ]


@pytest.mark.parametrize("arguments", [[], ["--whole"]])
def test_a_push_whose_jobs_all_passed_is_clean(
    judged: Callable[..., SimpleNamespace], arguments: list[str]
) -> None:
    result = judged((TESTS,), ("build", "success", 2), arguments=arguments)
    assert (result.code, result.verdict) == (0, ["VERDICT: CLEAN (runs 7)"])


def test_without_a_commit_the_newest_one_is_judged(
    judged: Callable[..., SimpleNamespace], pushed: str
) -> None:
    assert judged((TESTS,), sha=None).out[0] == f"Watching the runs of {pushed}."


@pytest.mark.parametrize("sha", ["24b0317c6", "HEAD", "A" * 40])
def test_anything_but_a_full_sha_is_refused(
    judge: Callable[..., SimpleNamespace], sha: str
) -> None:
    result = judge(sha)
    assert (
        (result.code, result.out)
        == (2, [f'ERROR: {sha!r} is not a full 40-character SHA; pass "$(git rev-parse HEAD)".'])
    )


@pytest.mark.usefixtures("pushed")
def test_a_push_no_workflow_watches_is_clean_without_a_run(
    judge: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    push: Callable[[dict[str, str]], str],
) -> None:
    github()
    result = judge(push({"notes.txt": "A note.\n"}))
    assert (result.code, result.verdict) == (0, ["VERDICT: CLEAN (no run)"])


def test_a_push_a_workflow_watches_is_not_clean_without_its_run(
    judge: Callable[..., SimpleNamespace], github: Callable[..., None], pushed: str
) -> None:
    github()
    result = judge(pushed)
    assert (result.code, result.waited, result.verdict) == (5, 300, ["VERDICT: NO RUN (deltahdl)"])


@pytest.mark.usefixtures("pushed")
def test_a_run_of_one_workflow_does_not_stand_for_another(
    judge: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    push: Callable[[dict[str, str]], str],
    ci_run: Callable[..., dict[str, Any]],
) -> None:
    github([[ci_run(name="markdownlint")]])
    assert judge(push({"src/box.cpp": "", "README.md": ""})).verdict == [
        "VERDICT: NO RUN (deltahdl)"
    ]


def test_a_run_is_watched_until_it_ends(judged: Callable[..., SimpleNamespace]) -> None:
    result = judged((TESTS,), endings=(None, None, None, "success"))
    assert (result.waited, result.verdict) == (120, ["VERDICT: CLEAN (runs 7)"])


@pytest.mark.parametrize(
    ("arguments", "verdict"),
    [
        ([], "VERDICT: RED, EARLY (1 job(s) failed while the run goes on)"),
        (["--whole"], "VERDICT: RED (runs 7)"),
    ],
)
def test_a_failure_ends_the_watch_unless_the_whole_run_is_wanted(
    judged: Callable[..., SimpleNamespace], arguments: list[str], verdict: str
) -> None:
    result = judged(
        ("build", "failure", 3),
        arguments=arguments,
        endings=(None, None, "failure"),
        logs={3: ["src/box.cpp:8:3: error: bad"]},
    )
    assert (result.code, result.verdict) == (1, [verdict])


def test_a_failed_job_is_shown_with_the_errors_in_its_log(
    judged: Callable[..., SimpleNamespace],
) -> None:
    result = judged(
        ("build", "failure", 3),
        endings=("failure",),
        logs={3: ["fine", "src/box.cpp:8:3: error: bad"]},
    )
    assert result.out[1:3] == ["FAILED: build (job 3, run 7)", "    src/box.cpp:8:3: error: bad"]


def test_a_list_of_runs_that_turns_empty_is_no_finished_watch(
    judge: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    pushed: str,
    ci_run: Callable[..., dict[str, Any]],
) -> None:
    github([[ci_run(conclusion=None)], []])
    with pytest.raises(RuntimeError, match="printed no run of .* after runs 7 had started"):
        judge(pushed)


def test_a_log_that_cannot_be_fetched_is_no_empty_log(
    judged: Callable[..., SimpleNamespace],
) -> None:
    with pytest.raises(
        RuntimeError, match="failed 4 times, the last with exit status 1: curl: .* 404"
    ):
        judged((UNIT, "failure", 3), endings=("failure",))


@pytest.mark.parametrize(("message", "code", "verdict"), [
    (IN_AREA, 1, "VERDICT: RED (runs 7)"), (IN_SIZE, 0, "VERDICT: CLEAN (runs 7)"),
    ("##[error]the coverage report lists no file", 1, "VERDICT: RED (runs 7)"),
    (EXITED, 1, "VERDICT: RED (runs 7)"),
])
def test_a_coverage_gap_counts_when_the_push_wrote_the_line(
    judged: Callable[..., SimpleNamespace], message: str, code: int, verdict: str
) -> None:
    result = judged((UNIT, "failure", 3), (TESTS,), endings=("failure",), logs={3: [message]})
    assert (result.code, result.verdict) == (code, [verdict])


@pytest.mark.parametrize("ending", ["skipped", "cancelled", "failure"])
def test_a_gap_an_unmeasured_push_left_is_counted_too(
    judged: Callable[..., SimpleNamespace],
    pushed: str,
    push: Callable[[dict[str, str]], str],
    earlier: list[dict[str, Any]],
    ending: str,
) -> None:
    result = judged(
        (UNIT, "failure", 3),
        endings=("failure",),
        sha=push({"src/other.cpp": "int Other();\n"}),
        logs={3: [IN_AREA], 1: [EXITED]},
        before={number: [(UNIT, ending if number == 1 else "success")] for number in range(1, 6)},
        earlier=[{**earlier[0], "headSha": pushed}, *earlier[1:]],
    )
    assert result.verdict == ["VERDICT: RED (runs 7)"]


def test_a_job_that_already_failed_in_each_of_the_last_five_runs_is_excused(
    judged: Callable[..., SimpleNamespace], earlier: list[dict[str, Any]]
) -> None:
    result = judged(
        ("old", "failure", 3),
        (TESTS, "success", 4),
        endings=("failure",),
        earlier=earlier,
        before={number: [("old", "failure")] for number in range(1, 6)},
    )
    assert result.verdict == ["VERDICT: CLEAN (runs 7)"]


def test_an_earlier_run_of_a_commit_git_does_not_know_raises(
    judged: Callable[..., SimpleNamespace],
) -> None:
    with pytest.raises(
        RuntimeError, match="exited with status 128: fatal: Not a valid commit name"
    ):
        judged(earlier=[{"databaseId": 1, "headSha": "a" * 40, "conclusion": "success"}])
