from types import SimpleNamespace

import judge_run
import pytest

SHA = "a" * 40
UNIT = judge_run.TIERS[0]
EXCUSED = "assert-cpp-definition-is-used"
TEST = "run-unit-tests-for-coverage"
RUNS = [{"databaseId": 7}, {"databaseId": 8}]


@pytest.fixture()
def watched(monkeypatch, job):
    def sweep(*names_and_endings, known=(), logs=None, times=1):
        jobs = [job(name, ending, number) for number, (name, ending) in enumerate(names_and_endings)]
        looked = []
        watch = judge_run.Watch("owner/name", lambda: looked.append(1) or set(known))
        monkeypatch.setattr(judge_run, "jobs_of", lambda slug, run_id: jobs)
        monkeypatch.setattr(judge_run, "job_log", lambda slug, job_id: (logs or {}).get(job_id, []))
        for _ in range(times):
            watch.sweep([{"databaseId": 7}])
        return SimpleNamespace(watch=watch, looked=looked)

    return sweep


@pytest.fixture()
def judged(watched, capsys):
    def give(*names_and_endings, findings=(), own=(), **options):
        watch = watched(*names_and_endings, **options).watch
        capsys.readouterr()
        code = judge_run.verdict(SHA, RUNS, watch, findings, own)
        return code, capsys.readouterr().out

    return give


@pytest.mark.parametrize(("name", "ending", "place"), [
    ("build", "failure", "failed"), ("build", "timed_out", "failed"), ("build", "startup_failure", "failed"), ("build", "action_required", "failed"),
    ("build", "cancelled", "cancelled"), (UNIT, "cancelled", "cancelled"), (EXCUSED, "failure", "excused"), ("old", "failure", "excused"),
    (TEST, "failure", "failed"),
])
def test_a_job_that_did_not_succeed_is_put_where_it_belongs(watched, name, ending, place):
    watch = watched((name, ending), known=["old"]).watch
    assert {at: getattr(watch, at) for at in ("failed", "cancelled", "excused") if getattr(watch, at)} == {place: [name]}


def test_a_coverage_gate_that_failed_is_kept_to_be_judged_later(watched, job):
    assert watched((UNIT, "failure"), known=[UNIT]).watch.coverage == [job(UNIT, "failure", 0)]


@pytest.mark.parametrize("ending", ["success", "skipped", "neutral", None])
def test_a_job_that_did_not_fail_is_not_judged(watched, ending):
    assert watched(("build", ending)).watch.reported == set()


@pytest.mark.parametrize(("name", "ending", "expected"), [
    ("build", "failure", "FAILED: build (job 0, run 7)\n    ##[error]bad\n"),
    ("old", "failure", "Already failing on main: old (failed in each of main's last 5 runs).\n"),
    (EXCUSED, "failure", f"Allowed to fail: {EXCUSED}.\n"),
    (UNIT, "failure", f"Coverage gate failed: {UNIT}; judged against the lines this push added once the run ends.\n"),
    ("build", "cancelled", ""),
])
def test_a_failure_is_reported_once_however_often_the_run_is_looked_at(watched, capsys, name, ending, expected):
    watched((name, ending), known=["old"], logs={0: ["fine", "##[error]bad"]}, times=3)
    assert capsys.readouterr().out == expected


@pytest.mark.parametrize(("jobs", "times"), [([("a", "failure"), ("b", "failure")], 1), ([("a", "success"), (UNIT, "failure")], 0)])
def test_what_already_fails_on_main_is_looked_up_at_most_once(watched, jobs, times):
    assert len(watched(*jobs).looked) == times


@pytest.mark.parametrize(("name", "is_test"), [
    (TEST, True), ("run-integration-tests-for-coverage", True), ("run-supplemental-e2e-tests-for-coverage", True), ("run-sv-tests-for-coverage", True),
    ("unit-test-ubuntu-1", True), ("supplemental-e2e-test-2", True), ("test-hooks", True), ("build-unit-tests-for-coverage", False),
    ("lint-tests-with-clang-tidy", False), ("assert-unit-tests-are-unit-tests", False),
])
def test_a_job_is_known_for_a_test_job_by_its_name(watched, name, is_test):
    assert watched((name, "skipped")).watch.tests == ({name: "skipped"} if is_test else {})


def test_a_test_job_still_running_is_not_counted(watched):
    assert watched((TEST, None)).watch.tests == {}


@pytest.mark.parametrize(("ending", "line", "expected"), [
    ("success", "run-sv-tests=passed", {"test-run-sv-tests": "passed"}), ("success", "run-sv-tests=untested", {"test-run-sv-tests": "untested"}),
    ("success", "run-sv-tests-key=script-tests-passed-1", {}), ("failure", "run-sv-tests=passed", {}),
])
def test_what_the_deciding_job_said_of_each_script_is_read_from_its_log(watched, ending, line, expected):
    assert watched((judge_run.SCRIPT_DECIDER, ending), logs={0: [line]}).watch.script_verdicts() == expected


def test_without_the_deciding_job_nothing_is_known_of_any_script(watched):
    assert watched(("build", "success")).watch.script_verdicts() == {}


@pytest.mark.parametrize(("said", "expected"), [("passed", []), ("untested", ["test-run-sv-tests"])])
def test_a_script_test_skipped_because_it_already_passed_counts_as_passed(watched, said, expected):
    jobs = [(judge_run.SCRIPT_DECIDER, "success"), ("test-run-sv-tests", "skipped")]
    assert watched(*jobs, logs={0: [f"run-sv-tests={said}"]}).watch.unpassed_tests() == expected


@pytest.mark.parametrize(("jobs", "expected"), [
    ([(TEST, "success")], []), ([(TEST, "failure")], []), ([(TEST, "skipped"), ("test-hooks", "cancelled")], [TEST, "test-hooks"]), ([], []),
])
def test_a_test_that_did_not_pass_and_is_not_already_reported_is_listed(watched, jobs, expected):
    assert watched(*jobs).watch.unpassed_tests() == expected


CASES = [
    ([(TEST, "success"), ("build", "success")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([("jsonlint", "success")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([(UNIT, "failure"), (TEST, "success")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([(UNIT, "failure"), (TEST, "skipped")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([(EXCUSED, "failure"), (TEST, "skipped")], {}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([("old", "failure"), (TEST, "success")], {"known": ["old"]}, 0, "VERDICT: CLEAN (runs 7, 8)"),
    ([("old", "failure"), (TEST, "skipped")], {"known": ["old"]}, 4, "VERDICT: TESTS DID NOT PASS (runs 7, 8)"),
    ([(TEST, "failure")], {"known": [TEST]}, 4, "VERDICT: TESTS DID NOT PASS (runs 7, 8)"),
    ([(TEST, "skipped"), ("build", "success")], {}, 4, "VERDICT: TESTS DID NOT PASS (runs 7, 8)"),
    ([(EXCUSED, "failure"), (TEST, "neutral")], {}, 4, "VERDICT: TESTS DID NOT PASS (runs 7, 8)"),
    ([("build", "failure"), (TEST, "skipped")], {}, 1, "VERDICT: RED (runs 7, 8)"),
    ([("build", "failure"), ("b", "cancelled")], {}, 1, "VERDICT: RED (runs 7, 8)"),
    ([(UNIT, "failure")], {"findings": ["a gap"]}, 1, "VERDICT: RED (runs 7, 8)"),
    ([(UNIT, "failure")], {"own": ["a reason"]}, 1, "VERDICT: RED (runs 7, 8)"),
    ([("build", "cancelled"), (TEST, "cancelled")], {}, 3, "VERDICT: SUPERSEDED (runs 7, 8): a newer push cancelled 2 job(s); judge that push's runs."),
]


@pytest.mark.parametrize(("jobs", "options", "code", "line"), CASES)
def test_a_run_gets_its_verdict_and_exit_code(judged, jobs, options, code, line):
    given, printed = judged(*jobs, **options)
    assert (given, [text for text in printed.splitlines() if text.startswith("VERDICT")]) == (code, [line])


@pytest.mark.parametrize(("jobs", "options", "code", "line"), CASES)
def test_only_a_clean_run_says_to_close_issues(judged, jobs, options, code, line):
    assert ("close it with gh issue close" in judged(*jobs, **options)[1]) is ("CLEAN" in line)


@pytest.mark.parametrize(("options", "expected"), [
    ({"findings": ["a gap"]}, "COVERAGE GAP ON A LINE THIS PUSH ADDED: a gap"), ({"own": ["a reason"]}, "COVERAGE TIER CHECK FAILED: a reason"),
])
def test_what_is_wrong_with_the_coverage_is_printed(judged, options, expected):
    assert expected in judged((UNIT, "failure"), **options)[1].splitlines()


def test_tests_skipped_behind_an_allowed_failure_are_counted_beside_it(judged):
    expected = f"1 test job(s) were skipped behind only the jobs allowed to fail ({UNIT}, {EXCUSED}), which counts as a success."
    assert expected in judged((UNIT, "failure"), (EXCUSED, "failure"), (TEST, "skipped"))[1].splitlines()


def test_tests_that_did_not_pass_are_listed_with_what_they_waited_behind(judged):
    printed = judged(("old", "failure"), (UNIT, "failure"), (TEST, "skipped"), known=["old"])[1].splitlines()
    assert printed[:3] == ["1 test job(s) did not pass, every one listed:", f"  skipped: {TEST}", f"Excused failures they waited behind: old, {UNIT}"]


def test_a_test_that_did_not_pass_behind_no_failure_says_so(judged):
    assert judged((TEST, "neutral"))[1].splitlines()[2] == "Excused failures they waited behind: none"


def test_a_workflow_that_started_no_run_is_named_with_what_it_watches(capsys):
    code = judge_run.no_run(SHA, {"a": [f"f{number}" for number in range(9)], "b": ["c"]}, ["a", "b"])
    assert (code, capsys.readouterr().out.splitlines()[:3]) == (5, [
        f"a watches f0, f1, f2, f3, f4, which this push changed, and started no run of {SHA} within five minutes.",
        f"b watches c, which this push changed, and started no run of {SHA} within five minutes.",
        "VERDICT: NO RUN (a, b)"])


def test_a_failure_while_the_run_goes_on_is_red_early(watched, capsys):
    watch = watched(("build", "failure")).watch
    capsys.readouterr()
    code = judge_run.early_red(SHA, watch)
    assert (code, capsys.readouterr().out.splitlines()[0]) == (1, "VERDICT: RED, EARLY (1 job(s) failed while the run goes on)")
