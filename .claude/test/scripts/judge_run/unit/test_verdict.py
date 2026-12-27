from collections.abc import Callable, Iterable, Sequence
from dataclasses import replace
from types import SimpleNamespace
from typing import Any

import pytest

import job_logs
import judge_run

SHA = "a" * 40
UNIT = judge_run.TIERS[0]
DEFINITION = "assert-cpp-definition-is-used-in-src"
TEST = "run-unit-tests-for-coverage"
RUNS = (
    {"databaseId": 7, "workflowName": "deltahdl"},
    {"databaseId": 8, "workflowName": "claude_hooks"},
)
FIRST = "b" * 40
LEFT_OUT = job_logs.Gap(UNIT, "left out", "Area()", None, None, SHA, FIRST)
GAP = job_logs.Gap(UNIT, "a gap", "Area()", "src/box.cpp", 8, SHA, FIRST)
OWN = job_logs.Failure("deltahdl", UNIT, UNIT, "a reason", SHA)
OLD = job_logs.Failure("claude_hooks", "a-hook", "a-hook", "the job failed", FIRST)
DEAD_ALIAS = "src/a.h:3:5: type alias p_t is reached from no root"
DEAD_MEMBER = "src/a.h:9:2: data member S::m is reached from no root"
DEAD = job_logs.Failure("deltahdl", DEFINITION, "p_t", DEAD_ALIAS, SHA, True)
GATES = "assert-coverage-unit-tests and assert-coverage-integration-tests"
STOPPED = (
    "The fixes of these come first and go out alone, and once they are pushed other work goes on"
    " without waiting for a run. The commit that fixes one names it, written as it stands here, and"
    " .claude/hooks/guard_bash.py refuses a push with a commit that changes src/, test/src/ or"
    " lib/cpp/ and names none. An open issue listed beside one joins the push that fixes it with"
    " Refs #N; file an issue for each problem that has none, but never for a lint error:"
)
BATCH = (
    "No other job is listed as failing, so the next batch of these gaps may begin, in the issues"
    " already started before any other. The commit that closes one names it, written as it stands"
    " here; a commit that fixes something else names none. A batch works towards GAP_AIM in"
    " .claude/hooks/rules.py, or all of them when fewer are listed, and goes out with fewer when"
    " there is a reason, which the user is told. An open issue listed beside one joins the push"
    " that closes it with Refs #N; file an issue for each problem that has none:"
)
OUT_OF_TIME = (
    "build was cancelled while its run went on, which GitHub does to a job that runs out of time,"
    " so it counts as failed."
)


def issue(number: int, text: str, *labels: str) -> judge_run.Issue:
    return judge_run.Issue(number, frozenset(labels), text)


@pytest.fixture(name="watched")
def fixture_watched(
    monkeypatch: pytest.MonkeyPatch, job: Callable[..., dict[str, Any]]
) -> Callable[..., SimpleNamespace]:
    def sweep(
        *names_and_endings: tuple[str, str | None],
        known: Iterable[str] = (),
        issues: Iterable[judge_run.Issue] = (),
        logs: dict[int, list[str]] | None = None,
        times: int = 1,
        ending: str | None = None,
    ) -> SimpleNamespace:
        run = {"status": "completed" if ending else "in_progress", "conclusion": ending}
        jobs = [
            job(name, ending, number) for number, (name, ending) in enumerate(names_and_endings)
        ]
        looked: list[int] = []

        def already_failing() -> set[str]:
            looked.append(1)
            return set(known)

        watch = judge_run.Watch("owner/name", SHA, already_failing, lambda: list(issues))
        monkeypatch.setattr(judge_run, "jobs_of", lambda slug, run_id: jobs)
        monkeypatch.setattr(judge_run, "job_log", lambda slug, job_id: (logs or {}).get(job_id, []))
        for _ in range(times):
            watch.sweep([{"databaseId": 7, "workflowName": "deltahdl", **run}])
        return SimpleNamespace(watch=watch, looked=looked)

    return sweep


@pytest.fixture(name="judged")
def fixture_judged(
    watched: Callable[..., SimpleNamespace], capsys: pytest.CaptureFixture[str]
) -> Callable[..., tuple[int, str]]:
    def give(
        *names_and_endings: tuple[str, str],
        coverage: judge_run.Coverage | None = None,
        runs: Sequence[dict[str, Any]] = RUNS,
        noted: dict[str, list[Any]] | None = None,
        **options: Any,
    ) -> tuple[int, str]:
        watch = watched(*names_and_endings, **options).watch
        watch.ended = replace(watch.ended, **(noted or {}))
        capsys.readouterr()
        code = judge_run.verdict(SHA, runs, watch, coverage or judge_run.Coverage())
        return code, capsys.readouterr().out

    return give


@pytest.mark.parametrize(
    ("name", "ending", "excused"),
    [
        ("build", "failure", False),
        ("build", "timed_out", False),
        ("build", "startup_failure", False),
        ("build", "action_required", False),
        (DEFINITION, "failure", False),
        ("old", "failure", True),
        (TEST, "failure", False),
    ],
)
def test_a_job_that_did_not_succeed_is_put_where_it_belongs(
    watched: Callable[..., SimpleNamespace], name: str, ending: str, excused: bool
) -> None:
    ended = watched((name, ending), known=["old"]).watch.ended
    assert (ended.jobs(excused), ended.jobs(not excused), replace(ended, failures=[])) == (
        [name], [], judge_run.Endings()
    )


def test_a_job_is_named_once_however_many_of_its_tests_failed(
    watched: Callable[..., SimpleNamespace],
) -> None:
    log = [*printed_test("A.Fails", "  FAILED  "), *printed_test("B.Fails", "  FAILED  ")]
    ended = watched((TEST, "failure"), logs={0: log}).watch.ended
    assert (len(ended.failures), ended.jobs(excused=False)) == (2, [TEST])


@pytest.mark.parametrize(
    ("jobs", "ending", "failed"),
    [
        ([("build", "cancelled"), (UNIT, "cancelled")], "cancelled", []),
        ([("build", "failure"), ("lint", "cancelled")], "cancelled", ["build"]),
        ([("build", "cancelled")], None, []),
        ([("build", "cancelled")], "failure", ["build"]),
        ([(UNIT, "failure"), ("build", "cancelled")], "failure", ["build"]),
        ([("lint", "failure"), ("build", "cancelled")], "failure", ["lint", "build"]),
        ([("a-shard-1", "failure"), ("a-shard-2", "cancelled")], "failure", ["a-shard-1"]),
        (
            [("a-shard-1", "failure"), ("b-shard-1", "cancelled")],
            "failure",
            ["a-shard-1", "b-shard-1"],
        ),
    ],
)
def test_a_cancelled_job_counts_as_failed_when_neither_its_run_nor_its_shards_explain_it(
    watched: Callable[..., SimpleNamespace],
    jobs: list[tuple[str, str]],
    ending: str | None,
    failed: list[str],
) -> None:
    assert watched(*jobs, ending=ending, times=2).watch.ended.jobs(excused=False) == failed


def test_a_job_that_ran_out_of_time_is_told_with_what_its_log_says(
    watched: Callable[..., SimpleNamespace], capsys: pytest.CaptureFixture[str]
) -> None:
    said = "##[error]The operation was canceled."
    watched(("build", "cancelled"), ending="failure", logs={0: [said]}, times=2)
    assert capsys.readouterr().out.splitlines() == [
        OUT_OF_TIME, "FAILED: build (job 0, run 7)", f"    {said}"
    ]


def test_a_coverage_gate_that_failed_is_kept_to_be_judged_later(
    watched: Callable[..., SimpleNamespace], job: Callable[..., dict[str, Any]]
) -> None:
    assert watched((UNIT, "failure"), known=[UNIT]).watch.ended.coverage == [
        job(UNIT, "failure", 0)
    ]


@pytest.mark.parametrize("ending", ["success", "skipped", "neutral", None])
def test_a_job_that_did_not_fail_is_not_judged(
    watched: Callable[..., SimpleNamespace], ending: str | None
) -> None:
    assert watched(("build", ending)).watch.reported == set()


@pytest.mark.parametrize(
    ("name", "ending", "expected"),
    [
        ("build", "failure", "FAILED: build (job 0, run 7)\n    ##[error]bad\n"),
        (
            "old",
            "failure",
            (
                "Already failing on main (failed in each of main's last 5 runs), but each failure"
                " stops a push: old (job 0, run 7)\n    ##[error]bad\n"
            ),
        ),
        (DEFINITION, "failure", f"FAILED: {DEFINITION} (job 0, run 7)\n    ##[error]bad\n"),
        (
            judge_run.TIERS[1],
            "failure",
            (
                f"Coverage gate failed: {judge_run.TIERS[1]}; judged against the lines this push"
                " added once the run ends, and each gap it reports stops a push.\n"
            ),
        ),
        (
            UNIT,
            "failure",
            (
                f"Coverage gate failed: {UNIT}; judged against the lines this push added once the"
                " run ends, and each gap it reports stops a push.\n"
            ),
        ),
        ("build", "cancelled", ""),
    ],
)
def test_a_failure_is_reported_once_however_often_the_run_is_looked_at(
    watched: Callable[..., SimpleNamespace],
    capsys: pytest.CaptureFixture[str],
    name: str,
    ending: str,
    expected: str,
) -> None:
    watched((name, ending), known=["old"], logs={0: ["fine", "##[error]bad"]}, times=3)
    assert capsys.readouterr().out == expected


@pytest.mark.parametrize(
    ("jobs", "times"),
    [([("a", "failure"), ("b", "failure")], 1), ([("a", "success"), (UNIT, "failure")], 0)],
)
def test_what_already_fails_on_main_is_looked_up_at_most_once(
    watched: Callable[..., SimpleNamespace], jobs: list[tuple[str, str]], times: int
) -> None:
    assert len(watched(*jobs).looked) == times


@pytest.mark.parametrize(
    ("name", "is_test"),
    [
        (TEST, True),
        ("run-integration-tests-for-coverage", True),
        ("run-supplemental-e2e-tests-for-coverage", True),
        ("run-sv-tests-for-coverage", True),
        ("unit-test-ubuntu-1", True),
        ("supplemental-e2e-test-2", True),
        ("test-hooks", True),
        ("build-unit-tests-for-coverage", False),
        ("lint-tests-with-clang-tidy-scan-verdict", False),
        ("assert-unit-tests-are-unit-tests", False),
    ],
)
def test_a_job_is_known_for_a_test_job_by_its_name(
    watched: Callable[..., SimpleNamespace], name: str, is_test: bool
) -> None:
    assert watched((name, "skipped")).watch.tests() == ({name: "skipped"} if is_test else {})


def test_a_test_job_still_running_is_not_counted(watched: Callable[..., SimpleNamespace]) -> None:
    assert watched((TEST, None)).watch.tests() == {}


@pytest.mark.parametrize(
    ("ending", "line", "expected"),
    [
        ("success", "run-sv-tests=passed", {"test-run-sv-tests": "passed"}),
        ("success", "run-sv-tests=untested", {"test-run-sv-tests": "untested"}),
        ("success", "run-sv-tests-key=script-tests-passed-1", {}),
        ("failure", "run-sv-tests=passed", {}),
    ],
)
def test_what_the_deciding_job_said_of_each_script_is_read_from_its_log(
    watched: Callable[..., SimpleNamespace], ending: str, line: str, expected: dict[str, Any]
) -> None:
    assert (
        watched((judge_run.SCRIPT_DECIDER, ending), logs={0: [line]}).watch.script_verdicts()
        == expected
    )


def test_without_the_deciding_job_nothing_is_known_of_any_script(
    watched: Callable[..., SimpleNamespace],
) -> None:
    assert watched(("build", "success")).watch.script_verdicts() == {}


@pytest.mark.parametrize(
    ("said", "expected"), [("passed", []), ("untested", ["test-run-sv-tests"])]
)
def test_a_script_test_skipped_because_it_already_passed_counts_as_passed(
    watched: Callable[..., SimpleNamespace], said: str, expected: list[str]
) -> None:
    jobs = [(judge_run.SCRIPT_DECIDER, "success"), ("test-run-sv-tests", "skipped")]
    assert watched(*jobs, logs={0: [f"run-sv-tests={said}"]}).watch.unpassed_tests() == expected


@pytest.mark.parametrize(
    ("jobs", "expected"),
    [
        ([(TEST, "success")], []),
        ([(TEST, "failure")], []),
        ([(TEST, "skipped"), ("test-hooks", "cancelled")], [TEST, "test-hooks"]),
        ([], []),
    ],
)
def test_a_test_that_did_not_pass_and_is_not_already_reported_is_listed(
    watched: Callable[..., SimpleNamespace], jobs: list[tuple[str, str]], expected: list[str]
) -> None:
    assert watched(*jobs).watch.unpassed_tests() == expected


LEFT_TO_THE_NEWER = (
    "VERDICT: SUPERSEDED (runs 7): a newer push started deltahdl again; judge that push's runs."
)
CASES: list[tuple[list[tuple[str, str]], dict[str, Any], int, str]] = [
    ([(TEST, "success"), ("build", "success")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([("jsonlint", "success")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([(UNIT, "failure"), (TEST, "success")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([(UNIT, "failure"), (TEST, "skipped")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([(DEFINITION, "failure"), (TEST, "success")], {}, 1, "VERDICT: RED (runs 7, 8)"),
    ([(DEFINITION, "failure"), (TEST, "skipped")], {}, 1, "VERDICT: RED (runs 7, 8)"),
    ([("old", "failure"), (TEST, "success")], {"known": ["old"]}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    (
        [("old", "failure"), (TEST, "skipped")],
        {"known": ["old"]},
        4,
        "VERDICT: TESTS DID NOT PASS (runs 7, 8)",
    ),
    ([(TEST, "failure")], {"known": [TEST]}, 4, "VERDICT: TESTS DID NOT PASS (runs 7, 8)"),
    ([(TEST, "skipped"), ("build", "success")], {}, 4, "VERDICT: TESTS DID NOT PASS (runs 7, 8)"),
    (
        [("old", "failure"), (TEST, "neutral")],
        {"known": ["old"]},
        4,
        "VERDICT: TESTS DID NOT PASS (runs 7, 8)",
    ),
    ([("build", "failure"), (TEST, "skipped")], {}, 1, "VERDICT: RED (runs 7, 8)"),
    (
        [("build", "failure"), ("b", "cancelled")],
        {"ending": "cancelled"},
        1,
        "VERDICT: RED (runs 7, 8)",
    ),
    (
        [(UNIT, "failure")],
        {"coverage": judge_run.Coverage(new=[GAP])},
        1,
        "VERDICT: RED (runs 7, 8)",
    ),
    (
        [(UNIT, "failure")],
        {"coverage": judge_run.Coverage(own=[OWN])},
        1,
        "VERDICT: RED (runs 7, 8)",
    ),
    (
        [(TEST, "success")],
        {"coverage": judge_run.Coverage(carried=[GAP])},
        1,
        "VERDICT: RED (runs 7, 8)",
    ),
    ([], {"coverage": judge_run.Coverage(carried=[GAP]), "runs": []}, 1, "VERDICT: RED (no run)"),
    ([(TEST, "success")], {"noted": {"standing": [OLD]}}, 1, "VERDICT: RED (runs 7, 8)"),
    ([], {"noted": {"standing": [OLD]}, "runs": []}, 1, "VERDICT: RED (no run)"),
    (
        [("build", "cancelled"), (TEST, "cancelled")],
        {"ending": "cancelled", "noted": {"replaced": ["deltahdl", "claude_hooks"]}},
        3,
        (
            "VERDICT: SUPERSEDED (runs 7, 8): a newer push started deltahdl, claude_hooks again;"
            " judge that push's runs."
        ),
    ),
    (
        [(TEST, "success")],
        {"ending": "cancelled", "noted": {"replaced": ["deltahdl"]}, "runs": RUNS[:1]},
        3,
        LEFT_TO_THE_NEWER,
    ),
    (
        [(UNIT, "failure"), ("lint", "cancelled")],
        {
            "ending": "cancelled", "noted": {"replaced": ["deltahdl"]}, "runs": RUNS[:1],
            "coverage": judge_run.Coverage(new=[GAP]),
        },
        3,
        LEFT_TO_THE_NEWER,
    ),
    (
        [("old", "failure"), (TEST, "cancelled")],
        {
            "ending": "cancelled", "noted": {"replaced": ["deltahdl"]}, "runs": RUNS[:1],
            "known": ["old"],
        },
        3,
        LEFT_TO_THE_NEWER,
    ),
    (
        [("build", "failure"), ("lint", "cancelled")],
        {"ending": "cancelled", "noted": {"replaced": ["deltahdl"]}, "runs": RUNS[:1]},
        1,
        "VERDICT: RED (runs 7)",
    ),
    (
        [("build", "success"), (TEST, "cancelled")],
        {"ending": "cancelled", "noted": {"replaced": ["deltahdl"]}},
        0,
        "VERDICT: CLEAN (runs 8; judged with the newer push: deltahdl)",
    ),
    (
        [("build", "failure")],
        {"noted": {"replaced": ["claude_hooks"]}},
        1,
        "VERDICT: RED (runs 7; judged with the newer push: claude_hooks)",
    ),
    (
        [("old", "failure"), (TEST, "skipped")],
        {"known": ["old"], "noted": {"replaced": ["claude_hooks"]}},
        4,
        "VERDICT: TESTS DID NOT PASS (runs 7; judged with the newer push: claude_hooks)",
    ),
    (
        [(UNIT, "failure"), (TEST, "cancelled")],
        {
            "ending": "cancelled", "noted": {"cancelled": ["Stopped.", "Stopped too."]},
            "coverage": judge_run.Coverage(new=[GAP]),
        },
        6,
        "VERDICT: CANCELLED (runs 7, 8): Stopped. Stopped too.",
    ),
    (
        [(TEST, "cancelled")],
        {"ending": "cancelled", "noted": {"cancelled": ["Stopped."], "replaced": ["claude_hooks"]}},
        6,
        "VERDICT: CANCELLED (runs 7): Stopped.",
    ),
    (
        [("build", "failure"), (TEST, "cancelled")],
        {"ending": "cancelled", "noted": {"cancelled": ["Stopped."]}},
        1,
        "VERDICT: RED (runs 7, 8)",
    ),
    (
        [(UNIT, "failure"), ("lint", "cancelled")],
        {"ending": "failure"},
        1,
        "VERDICT: RED (runs 7, 8)",
    ),
    (
        [("lint-shard-1", "failure"), ("lint-shard-2", "cancelled")],
        {"ending": "failure", "known": ["lint-shard-1"]},
        4,
        "VERDICT: TESTS DID NOT PASS (runs 7, 8)",
    ),
]


@pytest.mark.parametrize(("jobs", "options", "code", "line"), CASES)
def test_a_run_gets_its_verdict_and_exit_code(
    judged: Callable[..., tuple[int, str]],
    jobs: list[tuple[str, str]],
    options: dict[str, Any],
    code: int,
    line: str,
) -> None:
    given, printed = judged(*jobs, **options)
    assert (
        (given, [text for text in printed.splitlines() if text.startswith("VERDICT")])
        == (code, [line])
    )


@pytest.mark.parametrize(
    ("jobs", "options", "line"), [(jobs, options, line) for jobs, options, _, line in CASES]
)
def test_only_a_clean_run_says_to_close_issues(
    judged: Callable[..., tuple[int, str]],
    jobs: list[tuple[str, str]],
    options: dict[str, Any],
    line: str,
) -> None:
    assert ("close it with gh issue close" in judged(*jobs, **options)[1]) is ("CLEAN" in line)


@pytest.mark.parametrize(
    ("coverage", "expected"),
    [
        (
            judge_run.Coverage(new=[GAP]),
            f"COVERAGE GAP ON A LINE THIS PUSH ADDED: {UNIT}: a gap [src/box.cpp]",
        ),
        (
            judge_run.Coverage(new=[LEFT_OUT]),
            f"COVERAGE GAP ON A LINE THIS PUSH ADDED: {UNIT}: left out",
        ),
        (judge_run.Coverage(own=[OWN]), f"COVERAGE TIER CHECK FAILED: {UNIT}: a reason"),
        (
            judge_run.Coverage(carried=[GAP]),
            f"COVERAGE GAP STILL OPEN, FIRST CHARGED TO {FIRST}: {UNIT}: a gap [src/box.cpp]",
        ),
        (
            judge_run.Coverage(carried=[replace(GAP, sha=FIRST)]),
            (
                f"COVERAGE GAP STILL OPEN, FIRST CHARGED TO {FIRST}: {UNIT}: a gap [src/box.cpp];"
                " these runs did not measure it again"
            ),
        ),
    ],
)
def test_what_is_wrong_with_the_coverage_is_printed(
    judged: Callable[..., tuple[int, str]], coverage: judge_run.Coverage, expected: str
) -> None:
    assert expected in judged((UNIT, "failure"), coverage=coverage)[1].splitlines()


def test_a_push_that_started_no_run_names_no_run_to_close_an_issue_on(
    judged: Callable[..., tuple[int, str]],
) -> None:
    assert judged(runs=[]) == (0, "VERDICT: CLEAN (no run)\n")


def test_tests_skipped_behind_only_a_tier_gate_are_counted_beside_it(
    judged: Callable[..., tuple[int, str]],
) -> None:
    expected = (
        f"1 test job(s) were skipped behind only the tier coverage gates ({UNIT}),"
        " which counts as a success."
    )
    assert expected in judged((UNIT, "failure"), (TEST, "skipped"))[1].splitlines()


def test_a_src_definition_check_that_failed_beside_a_tier_gate_makes_the_run_red(
    judged: Callable[..., tuple[int, str]],
) -> None:
    code, printed = judged((UNIT, "failure"), (DEFINITION, "failure"), (TEST, "skipped"))
    assert (code, "VERDICT: RED (runs 7, 8)" in printed.splitlines()) == (1, True)


def test_tests_that_did_not_pass_are_listed_with_what_they_waited_behind(
    judged: Callable[..., tuple[int, str]],
) -> None:
    printed = judged(("old", "failure"), (UNIT, "failure"), (TEST, "skipped"), known=["old"])[
        1
    ].splitlines()
    assert printed[:3] == [
        "1 job(s) did not pass, every one listed:",
        f"  skipped: {TEST}",
        f"Excused failures they waited behind: old, {UNIT}",
    ]


def test_a_test_that_did_not_pass_behind_no_failure_says_so(
    judged: Callable[..., tuple[int, str]],
) -> None:
    assert (
        judged((TEST, "neutral"))[1].splitlines()[2] == "Excused failures they waited behind: none"
    )


def test_a_workflow_that_started_no_run_is_named_with_what_it_watches(
    capsys: pytest.CaptureFixture[str],
) -> None:
    code = judge_run.no_run(
        SHA, {"a": [f"f{number}" for number in range(9)], "b": ["c"]}, ["a", "b"]
    )
    assert (code, capsys.readouterr().out.splitlines()[:3]) == (
        5,
        [
            (
                "a watches f0, f1, f2, f3, f4, which this push changed, and started no run of"
                f" {SHA} within five minutes."
            ),
            (
                f"b watches c, which this push changed, and started no run of {SHA} within five"
                " minutes."
            ),
            "VERDICT: NO RUN (a, b)",
        ],
    )


def test_a_red_verdict_says_which_run_was_cancelled_beside_the_failure(
    judged: Callable[..., tuple[int, str]],
) -> None:
    printed = judged(("build", "failure"), noted={"cancelled": ["Stopped.", "Stopped too."]})[1]
    assert printed.splitlines()[:2] == ["VERDICT: RED (runs 7, 8)", "Stopped. Stopped too."]


def test_a_failure_of_an_earlier_push_is_printed_with_the_push_it_is_charged_to(
    judged: Callable[..., tuple[int, str]],
) -> None:
    assert judged((TEST, "success"), noted={"standing": [OLD]})[1].splitlines()[0] == (
        f"FAILURE STILL OPEN, FIRST CHARGED TO {FIRST}: a-hook: the job failed; these runs do not"
        " show it passing"
    )


def printed_test(name: str, ending: str) -> list[str]:
    return [f"[ RUN      ] {name}", f"[{ending}] {name} (3 ms)"]


@pytest.mark.parametrize(
    ("name", "ending", "log", "expected"),
    [
        ("build", "failure", ["##[error]bad"], [("build", "build", "the job failed in deltahdl")]),
        (
            "assert-cpp-definition-is-used-in-lib-cpp-verdict",
            "failure",
            [f"  Dead: {DEAD_ALIAS}", "##[error]Process completed with exit code 1."],
            [("assert-cpp-definition-is-used-in-lib-cpp-verdict", "p_t", DEAD_ALIAS)],
        ),
        (
            TEST,
            "failure",
            [
                *printed_test("A.Fails", "  FAILED  "),
                *printed_test("A.Passes", "       OK "),
                *printed_test("B.Fails", "  FAILED  "),
            ],
            [
                (TEST, "A.Fails", f"the test failed in {TEST}"),
                (TEST, "B.Fails", f"the test failed in {TEST}"),
            ],
        ),
        ("build", "cancelled", [], []),
        ("old", "failure", [], [("old", "old", "the job failed in deltahdl", True)]),
        (
            "old",
            "failure",
            printed_test("A.Fails", "  FAILED  "),
            [("old", "A.Fails", "the test failed in old", True)],
        ),
        (DEFINITION, "failure", [], [(DEFINITION, DEFINITION, "the job failed in deltahdl")]),
        (
            DEFINITION,
            "failure",
            [
                "Findings: 2",
                f"  Dead: {DEAD_ALIAS}",
                f"  Dead: {DEAD_MEMBER}",
                "##[error]Process completed with exit code 1.",
            ],
            [(DEFINITION, "p_t", DEAD_ALIAS), (DEFINITION, "S::m", DEAD_MEMBER)],
        ),
        (UNIT, "failure", [], []),
    ],
)
def test_a_failed_job_is_kept_by_the_name_of_each_test_that_failed_in_it(
    watched: Callable[..., SimpleNamespace],
    name: str,
    ending: str,
    log: list[str],
    expected: list[tuple[Any, ...]],
) -> None:
    ended = watched((name, ending), known=["old"], logs={0: log}, times=2).watch.ended
    assert ended.failures == [
        job_logs.Failure("deltahdl", job, test, said, SHA, *excused)
        for job, test, said, *excused in expected
    ]


@pytest.mark.parametrize(
    ("jobs", "step", "ending"),
    [
        (
            [("build", "failure"), (UNIT, "failure")],
            "Next: read each failing test's expected and actual values above,",
            [
                STOPPED,
                "  build",
                f"The 3 failure(s) of {GATES} wait until a run passes every other job; each is"
                " under stops in judge_run.json.",
            ],
        ),
        (
            [(UNIT, "failure")],
            "Next: close each open issue the last pushes name whose own problem this run shows",
            [BATCH, "  Area", f"  {UNIT}"],
        ),
    ],
)
def test_a_red_verdict_puts_every_other_job_before_the_gaps(
    judged: Callable[..., tuple[int, str]],
    jobs: list[tuple[str, str]],
    step: str,
    ending: list[str],
) -> None:
    coverage = judge_run.Coverage(new=[GAP], carried=[LEFT_OUT], own=[OWN])
    printed = judged(*jobs, coverage=coverage)[1].splitlines()
    assert (printed[-4].startswith(step), printed[-3:]) == (True, ending)


def test_a_gap_of_the_e2e_gate_comes_before_the_other_gaps() -> None:
    stops = [
        judge_run.Stop("Area", f"{gate}: a gap", FIRST, False) for gate in judge_run.TIERS
    ]
    assert judge_run.outside_the_gates(stops) == stops[2:]


@pytest.mark.parametrize(
    ("jobs", "ending", "silent"),
    [
        ([], "startup_failure", True),
        ([("build", "success"), ("lint", "skipped")], "failure", True),
        ([("build", "failure")], "failure", False),
        ([("old", "failure")], "failure", False),
        ([(UNIT, "failure")], "failure", False),
        ([("build", "cancelled")], "failure", False),
        ([("build", "cancelled")], "cancelled", False),
        ([("build", "failure")], "cancelled", False),
        ([], "cancelled", False),
        ([("build", "success")], "success", False),
        ([("build", "success")], None, False),
    ],
)
def test_a_run_that_fails_without_a_failed_job_is_a_failure_of_its_own(
    watched: Callable[..., SimpleNamespace],
    jobs: list[tuple[str, str]],
    ending: str | None,
    silent: bool,
) -> None:
    ended = watched(*jobs, known=["old"], ending=ending, times=3).watch.ended
    said = f"its run 7 ended in {ending} and lists no failed job"
    assert [failure for failure in ended.failures if not failure.job] == (
        [job_logs.Failure("deltahdl", "", "deltahdl.yml", said, SHA)] if silent else []
    )


def test_a_run_that_fails_without_a_failed_job_is_red_and_named(
    watched: Callable[..., SimpleNamespace], capsys: pytest.CaptureFixture[str]
) -> None:
    watch = watched(ending="startup_failure").watch
    code = judge_run.verdict(SHA, RUNS, watch, judge_run.Coverage())
    assert (code, capsys.readouterr().out.splitlines()[:2]) == (
        1,
        [
            "FAILED: deltahdl.yml: its run 7 ended in startup_failure and lists no failed job",
            "VERDICT: RED (runs 7, 8)",
        ],
    )


@pytest.mark.parametrize(
    ("text", "name", "expected"),
    [
        ("Lists `p_a`.", "p_a", True),
        ("Lists p_ab.", "p_a", False),
        ("Lists S::p_a.", "p_a", False),
        ("Lists p_a::x.", "p_a", False),
        ("Lists nothing.", "p_a", False),
    ],
)
def test_an_issue_names_a_name_only_where_it_stands_whole(
    text: str, name: str, expected: bool
) -> None:
    assert issue(1, text).names(name) is expected


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("What to do: Resolve the clash.", False),
        ("`a` Resolve `b`", False),
        ("Resolve (as today) the clash.", False),
        ("`Box::Resolve` fails.", False),
        ("Box::Resolve(type) fails.", False),
        ("ReResolve(type) fails.", False),
        ("Why `Resolve` fails.", True),
        ("Why Resolve(type) fails.", True),
    ],
)
def test_a_name_of_one_plain_word_counts_only_in_backticks_or_with_its_parentheses(
    text: str, expected: bool
) -> None:
    assert issue(1, text).names("Resolve") is expected


@pytest.mark.parametrize(
    ("text", "name", "expected"),
    [
        ("Resolve the clash.", "delta::Resolve", []),
        ("`Resolve` fails.", "delta::Resolve", [5]),
        ("delta::Resolve fails.", "delta::Resolve", [5]),
        ("DeclaredDims fails.", "delta::DeclaredDims", [5]),
        ("The build fails.", "build", []),
    ],
)
def test_a_name_is_listed_by_the_issues_that_write_it_as_a_name(
    watched: Callable[..., SimpleNamespace], text: str, name: str, expected: list[int]
) -> None:
    found = watched(issues=[issue(5, text)]).watch.listing(name)
    assert [held.number for held in found] == expected


@pytest.mark.parametrize(
    ("stop", "expected"),
    [
        (judge_run.Stop("delta::Box::Area", "a gap", FIRST, False), [5]),
        (judge_run.Stop("build", "the job failed", FIRST, True), []),
    ],
)
def test_a_decision_holds_a_named_failure_but_never_a_whole_job(
    watched: Callable[..., SimpleNamespace], stop: judge_run.Stop, expected: list[int]
) -> None:
    issues = [issue(5, "`Box::Area` and `build`", judge_run.DECISION), issue(6, "`Box::Area`")]
    waits = watched(issues=issues).watch.deciding(stop)
    assert [held.number for held in waits] == expected


@pytest.mark.parametrize(
    ("body", "expected"),
    [
        ("`Area` fails.", set()),
        ("## Failures that wait on it\n\n- `delta::Area`\n- `Suite.Case`", {
            "delta::Area", "Suite.Case"
        }),
        ("Asks of `Edge`.\r\n\r\n## Failures that wait on it\r\n\r\nNot `Side`:\r\n\r\n"
         "- `Map<int,  char>::At`\r\n\r\n## Clauses read\r\n\r\n- `Top`", {"Map<int, char>::At"}),
        ("### Failures that wait on it\n\n- `Area`", set()),
        ("", set()),
    ],
)
def test_only_what_its_own_section_lists_waits_on_an_issue(body: str, expected: set[str]) -> None:
    assert judge_run.waiting_names(body) == expected


@pytest.mark.parametrize(
    ("stop", "expected"),
    [
        (judge_run.Stop("delta::Area", "a gap", FIRST, False), [5]),
        (judge_run.Stop("Side", "a gap", FIRST, False), [5]),
        (judge_run.Stop("delta::Edge", "a gap", FIRST, False), []),
        (judge_run.Stop("build", "the job failed", FIRST, True), []),
    ],
)
def test_a_failure_waits_on_the_issue_that_lists_it_but_a_whole_job_never_does(
    watched: Callable[..., SimpleNamespace], stop: judge_run.Stop, expected: list[int]
) -> None:
    listing = replace(
        issue(5, "`delta::Area`, `Side`, `delta::Edge` and `build`"),
        waiting=frozenset({"delta::Area", "Side", "build"}),
    )
    issues = [listing, issue(6, "`delta::Area`", judge_run.DECISION)]
    waits = watched(issues=issues).watch.with_waits([stop])[0].waits
    assert [held.number for held in waits] == expected


@pytest.mark.parametrize(
    ("labels", "told"),
    [((judge_run.DECISION, "§6"), "needs decision, §6"), ((), "none")],
)
def test_a_failure_an_issue_lists_as_waiting_is_printed_with_its_labels(
    judged: Callable[..., tuple[int, str]], labels: tuple[str, ...], told: str
) -> None:
    printed = judged(
        (DEFINITION, "failure"),
        logs={0: [f"  Dead: {DEAD_ALIAS}"]},
        issues=[replace(issue(5, "`p_t`", *labels), waiting=frozenset({"p_t"}))],
    )[1].splitlines()
    assert [line for line in printed if line.startswith(("A DECISION", "WAITS", "RESEARCH"))] == [
        f"WAITS ON #5: p_t: {DEAD_ALIAS}; it stops a push unless autopilot skips one of its"
        f" labels: {told}.",
        *(["RESEARCH #5: its body has no section '## What each related clause gives'."]
          if labels else []),
    ]


def test_a_record_is_red_only_for_a_failure_that_is_not_excused() -> None:
    assert [
        judge_run.Record(SHA, failures).red() for failures in ([DEAD], [DEAD, OLD])
    ] == [False, True]


@pytest.mark.parametrize(
    ("job", "name", "whole"),
    [("", "deltahdl.yml", True), ("build", "build", True), ("build", "Suite.Case", False)],
)
def test_the_failure_of_a_run_or_a_job_as_a_whole_is_told_from_one_inside_it(
    job: str, name: str, whole: bool
) -> None:
    failure = job_logs.Failure("deltahdl", job, name, "it failed", SHA)
    assert [stop.whole for stop in judge_run.Record(SHA, [failure]).stops({})] == [whole]


def test_every_coverage_gate_stops_a_push() -> None:
    gaps = [replace(GAP, gate=gate, said=gate) for gate in judge_run.TIERS]
    failures = [replace(OWN, job=gate, name=gate, said=gate) for gate in judge_run.TIERS]
    stops = judge_run.Record(SHA, failures, gaps).stops({})
    assert [stop.said for stop in stops] == [
        *judge_run.TIERS, *(f"{gate}: {gate} [src/box.cpp]" for gate in judge_run.TIERS)
    ]


def test_a_gap_no_push_is_charged_with_stops_a_push_beside_the_charged_ones() -> None:
    reports = [
        job_logs.Report(said, "delta::Edge(int)", 3, path)
        for said, path in (
            ("a gap", "src/box.cpp"),
            ("a gap", None),
            ("a gap", "src/edge.cpp"),
            ("an older gap", None),
        )
    ]
    stops = judge_run.Record(SHA, [], [GAP]).stops({UNIT: reports})
    assert stops == [
        judge_run.Stop("Area", f"{UNIT}: a gap [src/box.cpp]", FIRST, False),
        *(
            judge_run.Stop("delta::Edge", f"{UNIT}: {said}", judge_run.EARLIER, False)
            for said in ("a gap [src/edge.cpp]", "an older gap")
        ),
    ]


def test_a_clean_verdict_still_names_what_stops_the_next_push(
    judged: Callable[..., tuple[int, str]],
) -> None:
    code, printed = judged(
        ("old", "failure"), (TEST, "success"), logs={0: [f"  Dead: {DEAD_ALIAS}"]}, known=["old"]
    )
    lines = printed.splitlines()
    after = lines[lines.index("VERDICT: CLEAN (runs 7, 8)") + 2:][:2]
    assert (code, after) == (0, [STOPPED, "  p_t"])


def test_an_open_issue_that_lists_a_name_is_printed_beside_it(
    judged: Callable[..., tuple[int, str]],
) -> None:
    printed = judged(("build", "failure"), issues=[issue(9, "Why `build` fails")])[1]
    assert printed.splitlines()[-1] == "  build  (open issue #9 lists it)"


def test_a_finding_a_decision_waits_on_is_printed_and_stops_a_push_too(
    judged: Callable[..., tuple[int, str]],
) -> None:
    printed = judged(
        (DEFINITION, "failure"),
        (TEST, "success"),
        logs={0: [f"  Dead: {DEAD_ALIAS}"]},
        issues=[issue(5, "`p_t`", judge_run.DECISION)],
    )[1].splitlines()
    assert [line for line in printed if line.startswith(("A DECISION", "  p_t"))] == [
        f"A DECISION IS OPEN IN #5: p_t: {DEAD_ALIAS}; it stops a push like any other failure,"
        " since no section '## Failures that wait on it' there lists it.",
        "  p_t  (open issue #5 lists it)",
    ]


@pytest.mark.parametrize(
    ("body", "expected"),
    [("`p_t`", ["RESEARCH #5: its body has no section '## What each related clause gives'."]),
     ("`p_t`\n\n## What each related clause gives\n\n- §6.18 says no more.", [])],
)
def test_a_decision_the_standard_was_not_searched_for_is_named(
    judged: Callable[..., tuple[int, str]], body: str, expected: list[str]
) -> None:
    printed = judged(
        (DEFINITION, "failure"),
        logs={0: [f"  Dead: {DEAD_ALIAS}"]},
        issues=[issue(5, body, judge_run.DECISION)],
    )[1].splitlines()
    assert [line for line in printed if line.startswith("RESEARCH")] == expected
