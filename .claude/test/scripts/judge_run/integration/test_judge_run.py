import fcntl
import json
import time
from collections.abc import Callable, Sequence
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

Runner = Callable[..., SimpleNamespace]
GitHub = Callable[..., None]
Push = Callable[[dict[str, str]], str]
Maker = Callable[..., dict[str, Any]]

UNIT = "assert-coverage-unit-tests"
TESTS = "run-unit-tests-for-coverage"
IN_BOX = " const is reached by no unit test [src/box.cpp]"
IN_AREA = f"##[error]line 8 of delta::Box::Area(){IN_BOX}"
EXITED = "##[error]Process completed with exit code 100."
IN_SIZE = f"##[error]line 4 of delta::Box::Size(){IN_BOX}"
CANCELLED = (
    "VERDICT: CANCELLED (runs 7): Run 7 of deltahdl was cancelled and no newer push started it"
    " again (GitHub notes nothing)."
)


def is_held(path: Path) -> bool:
    if not path.exists():
        return False
    with path.open() as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
    return False


@pytest.fixture(name="judged")
def fixture_judged(
    judge: Runner,
    github: GitHub,
    pushed: str,
    job: Maker,
    ci_run: Maker,
) -> Runner:
    def run(
        *jobs: Any,
        endings: Sequence[str | None] = ("success",),
        sha: str | None = pushed,
        before: dict[int, Any] | None = None,
        **served: Any,
    ) -> SimpleNamespace:
        listed = {**(before or {}), 7: jobs}
        github([[ci_run(conclusion=ending)] for ending in endings],
               {number: [job(*told) for told in each] for number, each in listed.items()}, **served)
        return judge(*([sha] if sha else []))

    return run


@pytest.fixture(name="earlier")
def fixture_earlier(repository: Path, pushed: str, git: Callable[..., str]) -> list[dict[str, Any]]:
    parent = git(repository, "rev-parse", f"{pushed}~1").strip()
    return [
        {"databaseId": number, "headSha": parent, "conclusion": "failure"} for number in range(1, 6)
    ]


def test_a_push_whose_jobs_all_passed_is_clean(judged: Runner) -> None:
    result = judged((TESTS,), ("build", "success", 2))
    assert (result.code, result.verdict) == (0, ["VERDICT: CLEAN (runs 7)"])


def test_without_a_commit_the_newest_one_is_judged(
    judged: Runner, pushed: str
) -> None:
    assert judged((TESTS,), sha=None).out[0] == f"Watching the runs of {pushed}."


@pytest.mark.parametrize("sha", ["24b0317c6", "HEAD", "A" * 40])
def test_anything_but_a_full_sha_is_refused(
    judge: Runner, sha: str
) -> None:
    result = judge(sha)
    assert (
        (result.code, result.out)
        == (2, [f'ERROR: {sha!r} is not a full 40-character SHA; pass "$(git rev-parse HEAD)".'])
    )


@pytest.mark.usefixtures("pushed")
def test_a_push_no_workflow_watches_is_clean_without_a_run(
    judge: Runner,
    github: GitHub,
    push: Push,
) -> None:
    github()
    result = judge(push({"notes.txt": "A note.\n"}))
    assert (result.code, result.verdict) == (0, ["VERDICT: CLEAN (no run)"])


def test_a_push_a_workflow_watches_is_not_clean_without_its_run(
    judge: Runner, github: GitHub, pushed: str
) -> None:
    github()
    result = judge(pushed)
    assert (result.code, result.waited, result.verdict) == (5, 300, ["VERDICT: NO RUN (deltahdl)"])


@pytest.mark.usefixtures("pushed")
def test_a_workflow_watches_a_file_whose_name_git_quotes(
    judge: Runner, github: GitHub, push: Push
) -> None:
    github()
    sha = push({"src/na\u00efve.cpp": "int a;\n"})
    assert judge(sha).verdict == ["VERDICT: NO RUN (deltahdl)"]


@pytest.mark.usefixtures("pushed")
def test_a_run_of_one_workflow_does_not_stand_for_another(
    judge: Runner,
    github: GitHub,
    push: Push,
    ci_run: Maker,
) -> None:
    github([[ci_run(name="markdownlint")]])
    assert judge(push({"src/box.cpp": "", "README.md": ""})).verdict == [
        "VERDICT: NO RUN (deltahdl)"
    ]


def test_a_run_is_watched_until_it_ends(judged: Runner) -> None:
    result = judged((TESTS,), endings=(None, None, None, "success"))
    assert (result.waited, result.verdict) == (120, ["VERDICT: CLEAN (runs 7)"])


def test_a_failure_does_not_end_the_watch_before_the_run_ends(judged: Runner) -> None:
    result = judged(
        ("build", "failure", 3),
        endings=(None, None, None, "failure"),
        logs={3: ["src/box.cpp:8:3: error: bad"]},
    )
    assert (result.code, result.waited, result.verdict) == (1, 120, ["VERDICT: RED (runs 7)"])


def test_the_lock_is_held_for_as_long_as_the_run_is_watched(
    judged: Runner, repository: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    seen: list[bool] = []

    def look(_: float = 0) -> None:
        seen.append(is_held(repository / ".git/judge_run.lock"))

    monkeypatch.setattr(time, "sleep", look)
    judged((TESTS,), endings=(None, None, "success"))
    look()
    assert seen == [True, False]


@pytest.fixture(name="held_during")
def fixture_held_during(
    judge: Runner,
    github: GitHub,
    ci_run: Maker,
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> Callable[[str, bool], list[bool]]:
    def run(sha: str, starts_deltahdl: bool) -> list[bool]:
        seen: list[bool] = []
        lock = repository / ".git/deltahdl_run.lock"
        endings = [(None, None), (None, None), ("success", None), ("success", "success")]
        monkeypatch.setattr(time, "sleep", lambda _: seen.append(is_held(lock)))
        runs = [
            [ci_run(8, other, "markdownlint"), *([ci_run(7, own)] if starts_deltahdl else [])]
            for own, other in endings
        ]
        github(runs, {7: [], 8: []})
        judge(sha)
        return seen

    return run


@pytest.mark.usefixtures("pushed")
@pytest.mark.parametrize(
    ("files", "expected"),
    [({"src/box.cpp": "", "README.md": ""}, [True, False]), ({"README.md": ""}, [False, False])],
)
def test_the_lock_of_deltahdl_is_held_only_until_its_own_run_has_ended(
    push: Push,
    held_during: Callable[[str, bool], list[bool]],
    files: dict[str, str],
    expected: list[bool],
) -> None:
    assert held_during(push(files), "src/box.cpp" in files) == expected


def test_a_second_watch_waits_for_the_first(
    judged: Runner, monkeypatch: pytest.MonkeyPatch
) -> None:
    asked: list[int] = []

    def flock(_: Any, operation: int) -> None:
        asked.append(operation)
        if operation & fcntl.LOCK_NB:
            raise BlockingIOError

    monkeypatch.setattr(fcntl, "flock", flock)
    result = judged((TESTS,))
    assert (asked, result.out[0].split(",")[0].endswith("judge_run.lock"), result.code) == (
        [fcntl.LOCK_EX | fcntl.LOCK_NB, fcntl.LOCK_EX] * 2, True, 0
    )


def test_a_failed_job_is_shown_with_the_errors_in_its_log(
    judged: Runner,
) -> None:
    result = judged(
        ("build", "failure", 3),
        endings=("failure",),
        logs={3: ["fine", "src/box.cpp:8:3: error: bad"]},
    )
    assert result.out[1:3] == ["FAILED: build (job 3, run 7)", "    src/box.cpp:8:3: error: bad"]


def test_a_list_of_runs_that_turns_empty_is_no_finished_watch(
    judge: Runner,
    github: GitHub,
    pushed: str,
    ci_run: Maker,
) -> None:
    github([[ci_run(conclusion=None)], []])
    with pytest.raises(RuntimeError, match="printed no run of .* after runs 7 had started"):
        judge(pushed)


def test_a_log_that_cannot_be_fetched_is_no_empty_log(
    judged: Runner,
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
    judged: Runner, message: str, code: int, verdict: str
) -> None:
    result = judged((UNIT, "failure", 3), (TESTS,), endings=("failure",), logs={3: [message]})
    assert (result.code, result.verdict) == (code, [verdict])


@pytest.mark.parametrize(("ending", "code", "verdict"), [
    ("failure", 1, "VERDICT: RED (runs 7)"),
    ("cancelled", 6, CANCELLED),
])
def test_a_job_cancelled_beside_a_failed_gate_is_judged_by_how_the_run_ended(
    judged: Runner, ending: str, code: int, verdict: str
) -> None:
    jobs = [(UNIT, "failure", 3), ("lint", "cancelled", 4)]
    result = judged(*jobs, endings=(ending,), logs={3: [IN_SIZE], 4: []})
    assert (result.code, result.verdict) == (code, [verdict])


@pytest.mark.parametrize(
    "wrapped",
    ["return Sum(a,", "Sum(a,", "a = Sum(a,", "if (Sum(a,", "auto b = Sum(a,", "Total b(a,"],
)
def test_a_gap_on_the_first_line_of_a_wrapped_statement_is_charged_to_the_push(
    judged: Runner, push: Push, wrapped: str
) -> None:
    said = "##[error]line 3 of delta::Edge(int, int) is reached by no unit test [src/edge.cpp]"
    result = judged(
        (UNIT, "failure", 3),
        endings=("failure",),
        sha=push({"src/edge.cpp": f"int Edge(int a,\n         int c) {{\n  {wrapped}\n"}),
        logs={3: [said]},
    )
    assert "COVERAGE GAP ON A LINE THIS PUSH ADDED" in "\n".join(result.out)


@pytest.mark.parametrize("ending", ["skipped", "cancelled", "failure"])
def test_a_gap_an_unmeasured_push_left_is_counted_too(
    judged: Runner,
    pushed: str,
    push: Push,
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


@pytest.fixture(name="failing_on_main")
def fixture_failing_on_main(judged: Runner, earlier: list[dict[str, Any]]) -> Runner:
    def run(*jobs: Any, ending: str = "failure", **served: Any) -> SimpleNamespace:
        return judged(
            ("old", ending, 3),
            *jobs,
            endings=(ending,),
            earlier=earlier,
            before={number: [("old", "failure")] for number in range(1, 6)},
            logs={3: ["##[error]bad"]},
            **served,
        )

    return run


@pytest.fixture(name="stopping")
def fixture_stopping(repository: Path) -> Callable[[], list[str]]:
    def read() -> list[str]:
        held = json.loads((repository / ".git/judge_run.json").read_text())
        return [stop["name"] for stop in held["stops"]]

    return read


def test_a_job_that_already_failed_in_each_of_the_last_five_runs_is_excused(
    failing_on_main: Runner,
) -> None:
    assert failing_on_main((TESTS, "success", 4)).verdict == ["VERDICT: CLEAN (runs 7)"]


def test_an_excused_job_out_of_time_is_listed_without_its_run(failing_on_main: Runner) -> None:
    late = {3: ["The job has exceeded the maximum execution time of 30m0s"]}
    result = failing_on_main((TESTS, "success", 4), ending="cancelled", notes=late)
    assert [line for line in result.out if "did not pass" in line or line.startswith("  c")] == [
        "1 job(s) did not pass, every one listed:", "  cancelled: old"
    ]


def test_a_job_that_already_failed_in_each_of_the_last_five_runs_still_stops_a_push(
    failing_on_main: Runner, stopping: Callable[[], list[str]]
) -> None:
    failing_on_main()
    assert stopping() == ["old"]


def test_an_earlier_run_of_a_commit_git_does_not_know_raises(
    judged: Runner,
) -> None:
    with pytest.raises(
        RuntimeError, match="exited with status 128: fatal: Not a valid commit name"
    ):
        judged(earlier=[{"databaseId": 1, "headSha": "a" * 40, "conclusion": "success"}])


@pytest.fixture(name="box")
def fixture_box(repository: Path, pushed: str, git: Callable[..., str]) -> str:
    return git(repository, "show", f"{pushed}:src/box.cpp")


@pytest.fixture(name="next_push")
def fixture_next_push(
    judged: Runner,
    push: Push,
    earlier: list[dict[str, Any]],
    pushed: str,
) -> Runner:
    judged((UNIT, "failure", 3), endings=("failure",), logs={3: [IN_AREA]})
    made: list[int] = []

    def run(
        files: dict[str, str] | None = None, ending: str = "failure", said: Sequence[str] = ()
    ) -> SimpleNamespace:
        made.append(1)
        return judged(
            (UNIT, ending, 3),
            (TESTS, "success", 4),
            endings=("success" if ending == "skipped" else ending,),
            sha=push(files or {"src/other.cpp": f"int Other{len(made)}();\n"}),
            logs={1: [IN_AREA], 3: said},
            before={1: [(UNIT, "failure", 1)]},
            earlier=[{**earlier[0], "headSha": pushed}],
        )

    return run


def still_open(result: SimpleNamespace) -> list[str]:
    return [line for line in result.out if line.startswith("COVERAGE GAP STILL OPEN")]


def test_a_gap_charged_to_a_push_keeps_the_next_one_red(
    next_push: Runner, pushed: str
) -> None:
    result = next_push(said=[IN_SIZE, IN_AREA])
    assert (result.code, result.verdict, still_open(result)) == (
        1,
        ["VERDICT: RED (runs 7)"],
        [
            (
                f"COVERAGE GAP STILL OPEN, FIRST CHARGED TO {pushed}: {UNIT}:"
                f" {IN_AREA.removeprefix('##[error]')}"
            )
        ],
    )


def test_a_gap_is_held_over_every_push_until_it_is_gone(
    next_push: Runner,
) -> None:
    said = [[IN_AREA], [IN_AREA], [IN_AREA], [IN_SIZE], [IN_AREA]]
    assert [next_push(said=lines).code for lines in said] == [1, 1, 1, 0, 0]


def test_a_gap_is_gone_once_its_gate_passes(next_push: Runner) -> None:
    assert [next_push(ending="success").code, next_push(said=[IN_AREA]).code] == [0, 0]


@pytest.mark.parametrize(
    ("ending", "said", "verdict"),
    [
        ("skipped", [], "VERDICT: RED (runs 7)"),
        ("failure", [EXITED], "VERDICT: RED (runs 7)"),
        ("cancelled", [], CANCELLED),
    ],
)
def test_a_run_that_shows_nothing_of_a_gap_does_not_drop_it(
    next_push: Runner, ending: str, said: list[str], verdict: str
) -> None:
    unseen = next_push(ending=ending, said=said)
    assert (
        (unseen.verdict, len(still_open(unseen)), len(still_open(next_push(said=[IN_AREA]))))
        == ([verdict], 1, 1)
    )


def test_a_push_that_starts_no_run_is_red_while_a_gap_is_open(
    next_push: Runner,
    judge: Runner,
    github: GitHub,
    push: Push,
) -> None:
    next_push(said=[IN_AREA])
    github()
    result = judge(push({"notes.txt": "A note.\n"}))
    assert (result.code, result.verdict) == (1, ["VERDICT: RED (no run)"])


@pytest.mark.parametrize(
    ("old", "new", "line"),
    [
        ("namespace delta {\n", "namespace delta {\n\nint a;\nint b;\n", 11),
        ("\nint Box::Size() const {\n  return size_;\n}\n", "", 4),
        ("int Box::Area() const {", "int Box::Area(int) const {", 8),
    ],
)
def test_a_gap_is_known_again_after_the_lines_around_it_changed(
    next_push: Runner, box: str, old: str, new: str, line: int
) -> None:
    changed = box.replace(old, new)
    given = "int" if "Area(int)" in changed else ""
    said = f"##[error]line {line} of delta::Box::Area({given}){IN_BOX}"
    results = [next_push({"src/box.cpp": changed}, said=[said]), next_push(said=[said])]
    assert [(result.code, len(still_open(result))) for result in results] == [(1, 1), (1, 1)]


@pytest.mark.parametrize("name", ["crate", "na\u00efve"])
def test_a_gap_is_known_again_in_a_file_that_was_renamed(
    next_push: Runner, repository: Path, git: Callable[..., str], name: str
) -> None:
    git(repository, "mv", "src/box.cpp", f"src/{name}.cpp")
    said = IN_AREA.replace("box", name)
    assert still_open(next_push(said=[said]))[0].endswith(f" [src/{name}.cpp]")


def test_a_gap_whose_line_was_written_anew_is_charged_to_the_push_that_wrote_it(
    next_push: Runner, box: str
) -> None:
    result = next_push(
        {"src/box.cpp": box.replace("size_ * size_", "2 * size_")}, said=[IN_AREA]
    )
    assert [line.split(":")[0] for line in result.out if line.startswith("COVERAGE GAP")] == [
        "COVERAGE GAP ON A LINE THIS PUSH ADDED"
    ]


def test_a_function_left_out_is_charged_once_however_often_it_is_called_anew(
    judged: Runner,
    push: Push,
) -> None:
    said = (
        "##[error]the unit export leaves out delta::Spare(int), which the binary maps [src/a.cpp]"
    )
    results = [
        judged(
            (UNIT, "failure", 3),
            endings=("failure",),
            sha=push({f"src/{name}.cpp": "int a = Spare(1);\n"}),
            logs={3: [said]},
        )
        for name in ("a", "b")
    ]
    assert [
        [line.split(" ")[2] for line in result.out if line.startswith("COVERAGE GAP")]
        for result in results
    ] == [["ON"], ["STILL"]]


def test_a_gap_no_push_was_charged_with_never_makes_a_push_red(
    next_push: Runner,
) -> None:
    next_push(ending="success")
    assert [next_push(said=[IN_SIZE, IN_AREA]).code for _ in range(2)] == [0, 0]


def test_judging_an_older_push_again_leaves_the_record_alone(
    next_push: Runner,
    judged: Runner,
    repository: Path,
    git: Callable[..., str],
    pushed: str,
) -> None:
    next_push(said=[IN_AREA])
    newest = git(repository, "rev-parse", "HEAD").strip()
    place = repository / ".git/judge_run.json"
    held = place.read_text()
    result = judged((TESTS,), sha=pushed)
    assert (
        (result.verdict, result.out[1], place.read_text())
        == (
            ["VERDICT: CLEAN (runs 7)"],
            f"The later push {newest} is judged already, so {place} stays as it is.",
            held,
        )
    )


@pytest.mark.usefixtures("pushed")
def test_an_older_push_judged_late_adds_only_what_no_later_push_ran_again(
    judge: Runner, github: GitHub, push: Push, ci_run: Maker, job: Maker
) -> None:
    older = push({"src/box.cpp": "int a;\n", "README.md": "One.\n"})
    newest = push({"README.md": "Two.\n"})
    runs = [ci_run(8, "failure", "markdownlint"), ci_run(7, "failure")]
    jobs = {7: [job("build", "failure", 3)], 8: [job("lint", "failure", 4)]}
    for sha, listed in ((newest, runs[:1]), (older, runs)):
        github([listed], jobs, logs={3: [], 4: []})
        judge(sha)
    held = json.loads(Path(".git/judge_run.json").read_text())
    assert (held["sha"], [(told["name"], told["charged"]) for told in held["stops"]]) == (
        newest, [("build", older), ("lint", newest)]
    )


def test_a_record_that_cannot_be_read_gives_no_verdict(
    judged: Runner, repository: Path
) -> None:
    (repository / ".git/judge_run.json").write_text("{")
    with pytest.raises(RuntimeError, match="judge_run.json, the record of .* cannot be read"):
        judged((TESTS,))


def test_a_red_verdict_leaves_what_it_listed_for_the_push_check(
    judged: Runner,
    repository: Path,
    pushed: str,
) -> None:
    log = ["[ RUN      ] Suite.Case", "bad", "[  FAILED  ] Suite.Case (3 ms)"]
    judged(
        (TESTS, "failure", 3), ("build", "failure", 4), endings=("failure",),
        logs={3: log, 4: []},
    )
    held = json.loads((repository / ".git/judge_run.json").read_text())
    assert (held["sha"], [failure["name"] for failure in held["failures"]]) == (
        pushed, ["Suite.Case", "build"]
    )


def test_a_clean_verdict_leaves_nothing_for_the_push_check(
    judged: Runner, repository: Path, pushed: str
) -> None:
    judged((TESTS, "failure", 3), endings=("failure",), logs={3: []})
    judged((TESTS,))
    assert json.loads((repository / ".git/judge_run.json").read_text()) == {
        "sha": pushed, "failures": [], "gaps": [], "stops": []
    }


def test_a_verdict_without_a_gate_still_holds_the_gaps_charged_before(
    next_push: Runner,
    judged: Runner,
    push: Push,
    repository: Path,
) -> None:
    next_push(said=[IN_AREA])
    sha = push({"src/new.cpp": "int New();\n"})
    judged(("build", "failure", 3), sha=sha, endings=("failure",), logs={3: []})
    held = json.loads((repository / ".git/judge_run.json").read_text())
    assert [entry["name"] for entry in held["failures"] + held["gaps"]] == [
        "build", "delta::Box::Area"
    ]


@pytest.fixture(name="then")
def fixture_then(
    judge: Runner,
    judged: Runner,
    github: GitHub,
    push: Push,
    ci_run: Maker,
) -> Runner:
    judged(("build", "failure", 3), endings=("failure",), logs={3: ["##[error]bad"]})
    made: list[str] = []

    def run(
        file: str, workflow: str | None, *jobs: tuple[str, str], **served: Any
    ) -> SimpleNamespace:
        made.append(file)
        listed = [
            {"id": number, "name": name, "status": "completed", "conclusion": ending}
            for number, (name, ending) in enumerate(jobs, 3)
        ]
        endings = [ending for _, ending in jobs]
        ended = next((told for told in ("cancelled", "failure") if told in endings), "success")
        runs = [ci_run(name=workflow, conclusion=ended)] if workflow else []
        github([runs], {7: listed, **served.pop("before", {})}, **served)
        result = judge(push({file: f"Text {len(made)}.\n"}))
        result.open = [line.split(": ")[1] for line in result.out if line.startswith("FAILURE ST")]
        return result

    return run


@pytest.mark.parametrize(
    ("asked", "verdict"),
    [
        (("README.md", "markdownlint", ("markdownlint", "success")), "VERDICT: RED (runs 7)"),
        (("README.md", "markdownlint", ("build", "success")), "VERDICT: RED (runs 7)"),
        (("notes.txt", None), "VERDICT: RED (no run)"),
        (("src/a.cpp", "deltahdl", ("build", "skipped")), "VERDICT: RED (runs 7)"),
        (("src/a.cpp", "deltahdl", ("build", "cancelled")), CANCELLED),
    ],
)
def test_a_failed_job_no_run_has_shown_passing_stays_open_over_later_pushes(
    then: Runner, asked: tuple[Any, ...], verdict: str
) -> None:
    results = [then(*asked), then("notes.txt", None)]
    assert [(result.verdict, result.open) for result in results] == [
        ([verdict], ["build"]), (["VERDICT: RED (no run)"], ["build"])
    ]


def test_a_job_that_passed_before_its_run_was_cancelled_is_no_longer_open(
    then: Runner, repository: Path, pushed: str
) -> None:
    then("src/a.cpp", "deltahdl", ("build", "success"), ("lint", "cancelled"))
    held = json.loads((repository / ".git/judge_run.json").read_text())
    assert (held["sha"], held["failures"]) == (pushed, [])


def test_a_failed_job_excused_in_a_later_run_stays_open(
    then: Runner,
    earlier: list[dict[str, Any]],
    job: Maker,
) -> None:
    result = then(
        "src/a.cpp", "deltahdl", ("build", "failure"),
        earlier=earlier, before={number: [job("build", "failure")] for number in range(1, 6)},
        logs={3: ["##[error]bad"]},
    )
    assert (result.out[1][:27], result.open) == ("Already failing on main (fa", ["build"])


def test_a_failed_job_that_passes_is_dropped_for_good(
    then: Runner,
) -> None:
    results = [then("src/a.cpp", "deltahdl", ("build", "success")), then("notes.txt", None)]
    assert [result.code for result in results] == [0, 0]


def test_a_job_that_fails_again_is_held_for_what_fails_now(
    then: Runner, repository: Path
) -> None:
    log = ["[ RUN      ] A.Fails", "[  FAILED  ] A.Fails (3 ms)"]
    then("src/a.cpp", "deltahdl", ("build", "failure"), logs={3: log})
    held = json.loads((repository / ".git/judge_run.json").read_text())
    assert [failure["name"] for failure in held["failures"]] == ["A.Fails"]


def test_a_failed_job_whose_workflow_is_gone_is_dropped(
    then: Runner, repository: Path, pushed: str
) -> None:
    (repository / ".github/workflows/deltahdl.yml").unlink()
    result = then("notes.txt", None)
    assert (result.code, result.out[2]) == (
        0,
        (
            f"DROPPED: build, charged to {pushed}, because no workflow is named deltahdl any more."
        ),
    )


def test_a_failed_job_its_workflow_holds_no_more_is_dropped(
    then: Runner, pushed: str
) -> None:
    result = then("src/a.cpp", "deltahdl", ("compile", "success"))
    assert (result.code, result.out[1]) == (
        0, f"DROPPED: build, charged to {pushed}, because deltahdl has no job build any more."
    )


def test_a_job_that_was_excused_keeps_no_issue_open_later_and_still_stops_a_push(
    failing_on_main: Runner,
    judge: Runner,
    github: GitHub,
    push: Push,
    stopping: Callable[[], list[str]],
) -> None:
    failing_on_main()
    github()
    result = judge(push({"notes.txt": "A note.\n"}))
    assert (result.verdict, stopping()) == (["VERDICT: CLEAN (no run)"], ["old"])


@pytest.mark.parametrize(
    ("ending", "said", "expected"),
    [
        ("failure", [IN_SIZE], ["delta::Box::Size"]),
        ("failure", [IN_SIZE, IN_AREA], ["delta::Box::Area", "delta::Box::Size"]),
        ("failure", [EXITED], [UNIT, "delta::Box::Area"]),
        ("skipped", [], ["delta::Box::Area"]),
        ("success", [], []),
    ],
)
def test_every_gap_the_gate_last_reported_stops_a_push(
    next_push: Runner,
    stopping: Callable[[], list[str]],
    ending: str,
    said: list[str],
    expected: list[str],
) -> None:
    next_push(ending=ending, said=said)
    assert stopping() == expected


@pytest.mark.parametrize("gate", ["assert-coverage-integration-tests", "assert-coverage-e2e-tests"])
def test_an_older_gap_of_the_other_gates_stops_a_push_that_keeps_no_issue_open(
    judged: Runner, stopping: Callable[[], list[str]], gate: str
) -> None:
    result = judged((gate, "failure", 3), endings=("failure",), logs={3: [IN_SIZE]})
    assert (result.verdict, stopping()) == (["VERDICT: CLEAN (runs 7)"], ["delta::Box::Size"])


def test_a_push_that_starts_no_run_keeps_the_gaps_last_reported(
    judge: Runner,
    github: GitHub,
    push: Push,
    earlier: list[dict[str, Any]],
    stopping: Callable[[], list[str]],
) -> None:
    gate = {"id": 3, "name": UNIT, "status": "completed", "conclusion": "failure"}
    github(jobs={1: [gate]}, logs={3: [IN_SIZE]}, earlier=earlier[:1])
    result = judge(push({"notes.txt": "A note.\n"}))
    assert (result.verdict, stopping()) == (["VERDICT: CLEAN (no run)"], ["delta::Box::Size"])


def test_a_finding_a_decision_waits_on_stops_a_push(
    judged: Runner, stopping: Callable[[], list[str]]
) -> None:
    judged(
        ("assert-cpp-definition-is-used-in-src", "failure", 3),
        endings=("failure",),
        logs={3: [
            "  Dead: src/v.h:5:1: type alias p_a is reached from no root",
            "  Dead: src/v.h:6:1: type alias p_b is reached from no root",
        ]},
        issues=[
            {"number": 5, "title": "Roots", "body": "Lists `p_a`.",
             "labels": [{"name": "needs decision"}]},
            {"number": 6, "title": "Other", "body": "Lists `p_b`.", "labels": []},
        ],
    )
    assert stopping() == ["p_a", "p_b"]


def test_a_finding_is_kept_with_the_labels_of_the_issue_it_waits_on(
    judged: Runner, repository: Path
) -> None:
    judged(
        ("assert-cpp-definition-is-used-in-src", "failure", 3),
        endings=("failure",),
        logs={3: [
            "  Dead: src/v.h:5:1: type alias p_a is reached from no root",
            "  Dead: src/v.h:6:1: type alias p_b is reached from no root",
        ]},
        issues=[
            {"number": 5, "title": "Roots of `p_b`",
             "body": "Asked.\n\n## Failures that wait on it\n\n- `p_a`\n",
             "labels": [{"name": "needs decision"}, {"name": "§6"}]},
        ],
    )
    stops = json.loads((repository / ".git/judge_run.json").read_text())["stops"]
    assert [(stop["name"], stop["waits"]) for stop in stops] == [
        ("p_a", {"#5": ["needs decision", "§6"]}), ("p_b", {})
    ]


@pytest.mark.parametrize("ending", ["startup_failure", "failure"])
def test_a_run_that_fails_without_a_failed_job_is_not_clean(
    judged: Runner, ending: str
) -> None:
    result = judged(endings=(ending,))
    assert (result.code, result.out[1], result.verdict) == (
        1,
        f"FAILED: deltahdl.yml: its run 7 ended in {ending} and lists no failed job",
        ["VERDICT: RED (runs 7)"],
    )
