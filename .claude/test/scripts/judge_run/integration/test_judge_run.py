import time

import pytest

UNIT = "assert-coverage-unit-tests"
TESTS = "run-unit-tests-for-coverage"
IN_AREA = "##[error]line 8 of delta::Box::Area() const is reached by no unit test"
IN_SIZE = "##[error]line 4 of delta::Box::Size() const is reached by no unit test"


@pytest.fixture()
def judge(run_script, monkeypatch):
    waits = []
    monkeypatch.setattr(time, "sleep", waits.append)

    def run(*arguments):
        result = run_script("judge_run.py", *arguments)
        result.waited = sum(waits)
        result.verdict = [line for line in result.out if line.startswith("VERDICT")]
        return result

    return run


@pytest.fixture()
def earlier(repository, pushed, git):
    parent = git(repository, "rev-parse", f"{pushed}~1").strip()
    return [{"databaseId": number, "headSha": parent, "conclusion": "failure"} for number in range(1, 6)]


@pytest.mark.parametrize("arguments", [[], ["--whole"]])
def test_a_push_whose_jobs_all_passed_is_clean(judge, github, pushed, job, ci_run, arguments):
    github([[ci_run()]], {7: [job(TESTS), job("build", number=2)]})
    result = judge(pushed, *arguments)
    assert (result.code, result.verdict) == (0, ["VERDICT: CLEAN (runs 7)"])


def test_without_a_commit_the_newest_one_is_judged(judge, github, pushed, job, ci_run):
    github([[ci_run()]], {7: [job(TESTS)]})
    assert judge().out[0] == f"Watching the runs of {pushed}."


@pytest.mark.parametrize("sha", ["24b0317c6", "HEAD", "A" * 40])
def test_anything_but_a_full_sha_is_refused(judge, sha):
    result = judge(sha)
    assert (result.code, result.out) == (2, [f"ERROR: {sha!r} is not a full 40-character SHA; pass \"$(git rev-parse HEAD)\"."])


def test_a_push_no_workflow_watches_is_clean_without_a_run(judge, github, pushed, push):
    github()
    result = judge(push({"notes.txt": "A note.\n"}))
    assert (result.code, result.verdict) == (0, ["VERDICT: CLEAN (no run)"])


def test_a_push_a_workflow_watches_is_not_clean_without_its_run(judge, github, pushed):
    github()
    result = judge(pushed)
    assert (result.code, result.waited, result.verdict) == (5, 300, ["VERDICT: NO RUN (deltahdl)"])


def test_a_run_of_one_workflow_does_not_stand_for_another(judge, github, pushed, push, ci_run):
    github([[ci_run(name="markdownlint")]])
    assert judge(push({"src/box.cpp": "", "README.md": ""})).verdict == ["VERDICT: NO RUN (deltahdl)"]


def test_a_run_is_watched_until_it_ends(judge, github, pushed, job, ci_run):
    running = [ci_run(conclusion=None)]
    github([running, running, running, [ci_run()]], {7: [job(TESTS)]})
    result = judge(pushed)
    assert (result.waited, result.verdict) == (120, ["VERDICT: CLEAN (runs 7)"])


@pytest.mark.parametrize(("arguments", "verdict"), [
    ([], "VERDICT: RED, EARLY (1 job(s) failed while the run goes on)"), (["--whole"], "VERDICT: RED (runs 7)"),
])
def test_a_failure_ends_the_watch_unless_the_whole_run_is_wanted(judge, github, pushed, job, ci_run, arguments, verdict):
    running = [ci_run(conclusion=None)]
    github([running, running, [ci_run(conclusion="failure")]], {7: [job("build", "failure", 3)]}, {3: ["src/box.cpp:8:3: error: bad"]})
    result = judge(pushed, *arguments)
    assert (result.code, result.verdict) == (1, [verdict])


def test_a_failed_job_is_shown_with_the_errors_in_its_log(judge, github, pushed, job, ci_run):
    github([[ci_run(conclusion="failure")]], {7: [job("build", "failure", 3)]}, {3: ["fine", "src/box.cpp:8:3: error: bad"]})
    assert judge(pushed).out[1:3] == ["FAILED: build (job 3, run 7)", "    src/box.cpp:8:3: error: bad"]


def test_a_list_of_runs_that_turns_empty_is_no_finished_watch(judge, github, pushed, job, ci_run):
    github([[ci_run(conclusion=None)], []])
    with pytest.raises(RuntimeError, match="printed no run of .* after runs 7 had started"):
        judge(pushed)


def test_a_log_that_cannot_be_fetched_is_no_empty_log(judge, github, pushed, job, ci_run):
    github([[ci_run(conclusion="failure")]], {7: [job(UNIT, "failure", 3)]})
    with pytest.raises(RuntimeError, match="failed 4 times, the last with exit status 1: curl: .* 404"):
        judge(pushed)


@pytest.mark.parametrize(("message", "code", "verdict"), [
    (IN_AREA, 1, "VERDICT: RED (runs 7)"), (IN_SIZE, 0, "VERDICT: CLEAN (runs 7)"),
    ("##[error]the coverage report lists no file", 1, "VERDICT: RED (runs 7)"),
])
def test_a_coverage_gap_counts_when_the_push_wrote_the_line(judge, github, pushed, job, ci_run, message, code, verdict):
    github([[ci_run(conclusion="failure")]], {7: [job(UNIT, "failure", 3), job(TESTS)]}, {3: [message]})
    result = judge(pushed)
    assert (result.code, result.verdict) == (code, [verdict])


def test_a_gap_an_unmeasured_push_left_is_counted_too(judge, github, pushed, push, job, ci_run, earlier):
    jobs = {number: [job(UNIT, "skipped" if number == 1 else "success")] for number in range(1, 6)}
    unmeasured = [{**earlier[0], "headSha": pushed}, *earlier[1:]]
    github([[ci_run(conclusion="failure")]], {**jobs, 7: [job(UNIT, "failure", 3)]}, {3: [IN_AREA]}, unmeasured)
    assert judge(push({"src/other.cpp": "int Other();\n"})).verdict == ["VERDICT: RED (runs 7)"]


def test_a_job_that_already_failed_in_each_of_the_last_five_runs_is_excused(judge, github, pushed, job, ci_run, earlier):
    jobs = {number: [job("old", "failure")] for number in range(1, 6)}
    github([[ci_run(conclusion="failure")]], {**jobs, 7: [job("old", "failure", 3), job(TESTS, number=4)]}, {}, earlier)
    assert judge(pushed).verdict == ["VERDICT: CLEAN (runs 7)"]


def test_an_earlier_run_of_a_commit_git_does_not_know_raises(judge, github, pushed, ci_run):
    github([[ci_run()]], {7: []}, {}, [{"databaseId": 1, "headSha": "a" * 40, "conclusion": "success"}])
    with pytest.raises(RuntimeError, match="exited with status 128: fatal: Not a valid commit name"):
        judge(pushed)
