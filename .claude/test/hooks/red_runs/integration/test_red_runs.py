import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import red_runs
import rules

SHA = "a" * 40


@pytest.fixture(name="work")
def fixture_work(repository: Path, git: Callable[..., str]) -> Path:
    (repository / "src/spare.cpp").write_text("static int Spare() { return 2; }\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Change it")
    git(repository, "branch", "other")
    return repository


@pytest.fixture(name="record")
def fixture_record(work: Path, git: Callable[..., str]) -> Callable[..., Path]:
    def write(stops: list[dict[str, Any]]) -> Path:
        sha = git(work, "rev-parse", "origin/main").strip()
        (work / ".git/judge_run.json").write_text(json.dumps({"sha": sha, "stops": stops}))
        return work

    return write


@pytest.fixture(name="red")
def fixture_red(work: Path) -> Path:
    path = work / ".git/judge_run.json"
    path.write_text(
        json.dumps({
            "sha": SHA,
            "failures": [],
            "gaps": [],
            "stops": [
                {"name": name, "said": "the test failed in a-job", "charged": SHA}
                for name in ("Suite.First", "Suite.Second")
            ],
        })
    )
    return work


@pytest.fixture(name="gaps")
def fixture_gaps(record: Callable[..., Path]) -> Callable[..., Path]:
    def leave(*names: str, others: tuple[str, ...] = ()) -> Path:
        return record([
            {"name": name, "said": f"assert-coverage-unit-tests: line 3 of {name}", "charged": SHA}
            for name in names
        ] + [{"name": name, "said": "the test failed in a-job", "charged": SHA} for name in others])

    return leave


@pytest.fixture(name="waiting")
def fixture_waiting(record: Callable[..., Path]) -> Callable[..., Path]:
    def leave(*held: str) -> Path:
        waits = {"delta::Area": {"#5": ["needs decision"]}, **dict.fromkeys(held, {})}
        return record([
            {
                "name": name,
                "said": f"assert-coverage-unit-tests: line 3 of {name}",
                "charged": SHA,
                "waits": by,
            }
            for name, by in waits.items()
        ])

    return leave


def functions(count: int) -> list[str]:
    return [f"delta::Box{number}" for number in range(count)]


@pytest.mark.parametrize(
    ("arguments", "expected"),
    [
        ("", ["HEAD"]),
        (" origin", ["HEAD"]),
        (" 2>&1", ["HEAD"]),
        (" origin main > log", ["main"]),
        (" origin main", ["main"]),
        (" -u origin main", ["main"]),
        (" origin +main", ["main"]),
        (" origin HEAD", ["HEAD"]),
        (" origin other:main", ["other"]),
        (" origin HEAD~1:refs/heads/main", ["HEAD~1"]),
        (" origin :main", ["HEAD"]),
        (" origin other HEAD:main", ["HEAD"]),
        (" origin \"$(git rev-parse HEAD)\":main", ["HEAD"]),
        (" origin $branch", ["HEAD"]),
        (" origin `git branch --show-current`", ["HEAD"]),
        (" origin \"$(git branch", ["HEAD"]),
        (" origin 'refs/heads/*:refs/heads/*'", ["main"]),
        (" origin :", ["main"]),
        (" --all", ["main"]),
        (" --mirror origin", ["main"]),
        (" origin other", []),
        (" origin main:other", []),
        (" origin --delete other", []),
        (" --tags", []),
        (" origin v1.0", []),
    ],
)
def test_what_a_push_sends_to_main_is_read_from_its_arguments(
    work: Path, arguments: str, expected: list[str]
) -> None:
    assert red_runs.tips(work, arguments) == expected


@pytest.mark.parametrize(
    ("upstream", "expected"), [(None, []), ("origin/main", ["HEAD"]), ("origin/other", [])]
)
def test_a_push_of_another_branch_goes_where_git_is_told_to_send_it(
    work: Path, git: Callable[..., str], upstream: str | None, expected: list[str]
) -> None:
    git(work, "push", "--quiet", "origin", "other")
    git(work, "switch", "--quiet", "other")
    git(work, "config", "push.default", "upstream")
    if upstream:
        git(work, "branch", "--quiet", "--set-upstream-to", upstream)
    assert red_runs.tips(work, "") == expected


def test_head_of_another_branch_is_not_main(work: Path, git: Callable[..., str]) -> None:
    git(work, "switch", "--quiet", "other")
    assert not red_runs.tips(work, " origin HEAD")


def test_a_record_is_the_same_one_in_every_worktree(
    work: Path, git: Callable[..., str], tmp_path: Path
) -> None:
    git(work, "worktree", "add", "--quiet", str(tmp_path / "tree"), "other")
    places = [red_runs.record_path(root).resolve() for root in (tmp_path / "tree", work)]
    assert places == [(work / ".git/judge_run.json").resolve()] * 2


@pytest.mark.parametrize("message", ["", "Asked for by the user"])
def test_a_push_that_names_no_failure_is_told_every_one(red: Path, message: str) -> None:
    said = "\n".join(red_runs.problems(red, [" origin main"], message))
    assert [line for line in said.splitlines() if line.startswith("  ")] == [
        f"  {name}: the test failed in a-job (charged to {SHA})"
        for name in ("Suite.First", "Suite.Second")
    ]


@pytest.mark.parametrize("message", ["", "Fixes delta::Box0."])
def test_a_push_held_by_a_long_list_is_told_the_first_and_where_the_rest_are(
    gaps: Callable[..., Path], message: str
) -> None:
    root = gaps(*functions(rules.LEAST_GAPS + 5))
    said = red_runs.problems(root, [""], message)[0].splitlines()
    left = rules.LEAST_GAPS + 5 - len(message.split()[1:]) - red_runs.SHOWN_NAMES
    listed = [line for line in said if line.startswith("  ")]
    assert (len(listed), listed[-1]) == (
        red_runs.SHOWN_NAMES + 1,
        f"  and {left} more, every one under stops in {red_runs.record_path(root)}",
    )


def test_a_failed_run_is_the_sole_job_until_none_is_listed(work: Path, red: Path) -> None:
    told = red_runs.sole_job(red)
    (work / ".git/judge_run.json").write_text('{"stops": []}')
    assert (told, red_runs.sole_job(work)) == (
        f"{rules.RED_RULES} The failures: Suite.First, Suite.Second.", None
    )


def test_a_long_list_of_failures_is_cut_and_says_where_it_is_whole(work: Path) -> None:
    path = work / ".git/judge_run.json"
    stops = [
        {"name": f"Suite.Case{number}", "said": "it failed", "charged": SHA}
        for number in [*range(red_runs.SHOWN_NAMES + 2), 0]
    ]
    path.write_text(json.dumps({"stops": stops}))
    assert (red_runs.sole_job(work) or "").endswith(
        f"Suite.Case11 and 2 more, every one under stops in {red_runs.record_path(work)}."
    )


@pytest.mark.parametrize(
    ("held", "skipped", "message", "refused"),
    [
        (["delta::Edge"], [], "Fixes delta::Edge.", True),
        (["delta::Edge"], ["needs decision"], "Fixes delta::Edge.", False),
        (["delta::Edge"], ["needs decision"], "Fixes delta::Area.", True),
        (["delta::Edge", "delta::Side"], ["needs decision"], "Fixes delta::Edge.", True),
        ([], ["needs decision"], "Change it", False),
        ([], ["later"], "Change it", True),
    ],
)
def test_a_gap_that_waits_on_a_skipped_issue_holds_no_push(
    waiting: Callable[..., Path], held: list[str], skipped: list[str], message: str, refused: bool
) -> None:
    said = red_runs.problems(waiting(*held), [""], message, frozenset(skipped))
    assert bool(said) is refused


@pytest.mark.parametrize("message", ["Change it", "Fixes delta::Edge."])
def test_a_refusal_names_the_failures_left_out_of_it(
    waiting: Callable[..., Path], message: str
) -> None:
    root = waiting("delta::Edge", "delta::Side")
    said = red_runs.problems(root, [""], message, frozenset(["needs decision"]))[0]
    assert "each waits on: delta::Area (#5)." in said


@pytest.mark.parametrize(
    ("held", "ending"),
    [
        ([], None),
        (["delta::Edge"], " each waits on: delta::Area (#5)."),
    ],
)
def test_only_a_failure_that_holds_a_push_is_the_sole_job(
    waiting: Callable[..., Path], held: list[str], ending: str | None
) -> None:
    told = red_runs.sole_job(waiting(*held), frozenset(["needs decision"]))
    assert (told or "None").endswith(str(ending))


@pytest.mark.parametrize("name", ["Suite.First", "Suite.Second"])
def test_a_push_whose_change_names_one_failure_goes_through(
    red: Path, git: Callable[..., str], name: str
) -> None:
    git(red, "commit", "--quiet", "--amend", "--message", f"Mend {name}")
    git(red, "commit", "--quiet", "--allow-empty", "--message", "Change nothing")
    assert not red_runs.problems(red, [" origin main"], "")


@pytest.mark.parametrize("message", ["", "Mend Suite.First"])
def test_a_change_that_names_no_failure_goes_with_no_fix(
    red: Path, git: Callable[..., str], message: str
) -> None:
    stray = git(red, "rev-parse", "--short", "HEAD").strip()
    (red / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(red, "commit", "--quiet", "--all", "--message", "Mend Suite.Second")
    said = red_runs.problems(red, [""], message)[0]
    assert f"without naming a failure of another job: {stray}. The fixes" in said


@pytest.mark.parametrize("name", ["delta::Area", "Suite.First"])
def test_a_commit_closes_no_gap_until_every_other_job_passes(
    gaps: Callable[..., Path], name: str
) -> None:
    root = gaps("delta::Area", others=("Suite.First",))
    said = "\n".join(red_runs.commit_problems(root, f"Mend {name}"))
    assert [line for line in said.splitlines() if line.startswith("  ")] == (
        [f"  Suite.First: the test failed in a-job (charged to {SHA})"]
        if name == "delta::Area" else []
    )


def test_the_fix_of_another_job_goes_out_with_no_batch_of_gaps(
    gaps: Callable[..., Path], git: Callable[..., str]
) -> None:
    root = gaps(*functions(3), others=("Suite.First",))
    git(root, "commit", "--quiet", "--amend", "--message", "Mend Suite.First")
    assert not red_runs.problems(root, [""], "")


@pytest.mark.parametrize(
    ("others", "told"),
    [
        (("Suite.First",), f"{rules.RED_RULES} The failures: Suite.First."),
        ((), f"{rules.GAP_RULES} The functions with gaps: delta::Area."),
    ],
)
def test_the_gaps_are_the_sole_job_only_once_every_other_job_passes(
    gaps: Callable[..., Path], others: tuple[str, ...], told: str
) -> None:
    assert red_runs.sole_job(gaps("delta::Area", others=others)) == told


@pytest.mark.parametrize(
    "held",
    [
        red_runs.batch_problems,
        lambda root: red_runs.commit_problems(root, "Test Area"),
        lambda root: [red_runs.sole_job(root)],
    ],
)
def test_the_next_batch_waits_for_an_issue_that_is_not_settled(
    owing: Callable[[str], str], repository: Path, held: Callable[[Path], list[str]]
) -> None:
    sha = owing("OPEN")
    assert held(repository)[0].startswith(f"{rules.SETTLE_RULES} The 1 left: #5 ({sha[:9]}).")


def test_a_push_of_a_batch_waits_for_an_issue_that_is_not_settled(
    owing: Callable[[str], str], repository: Path, git: Callable[..., str]
) -> None:
    owing("OPEN")
    (repository / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Test Area")
    assert red_runs.problems(repository, [""], "")[0].startswith(rules.SETTLE_RULES)


def test_the_next_batch_begins_once_every_issue_is_settled(
    owing: Callable[[str], str], repository: Path
) -> None:
    owing("CLOSED")
    assert not red_runs.commit_problems(repository, "Test Area")


def test_the_next_batch_waits_for_the_verdict_of_the_last_push(
    gaps: Callable[..., Path], git: Callable[..., str]
) -> None:
    root = gaps("delta::Area")
    git(root, "push", "--quiet", "origin", "main")
    latest = git(root, "rev-parse", "HEAD").strip()
    assert f"judge_run.py {latest} first" in red_runs.batch_problems(root)[0]


@pytest.mark.parametrize(
    ("text", "told"), [(None, ""), ('{"stops": []}', ""), ("{", "cannot be read (JSONDecodeError")]
)
def test_an_edit_waits_only_for_what_a_record_lists(
    work: Path, text: str | None, told: str
) -> None:
    if text is not None:
        (work / ".git/judge_run.json").write_text(text)
    said = " ".join(red_runs.batch_problems(work))
    assert (told in said, bool(said)) == (True, bool(told))


@pytest.mark.parametrize(
    ("listed", "closed", "held"),
    [
        (rules.LEAST_GAPS + 5, rules.LEAST_GAPS - 1, True),
        (rules.LEAST_GAPS + 5, rules.LEAST_GAPS, False),
        (3, 2, True),
        (3, 3, False),
    ],
)
def test_a_push_closes_the_least_number_of_gaps_or_every_one_when_fewer_are_listed(
    gaps: Callable[..., Path], listed: int, closed: int, held: bool
) -> None:
    root = gaps(*functions(listed))
    message = "\n".join(f"Fixes {name}." for name in functions(closed))
    assert bool(red_runs.problems(root, [""], message)) is held


def test_a_push_that_closes_too_few_gaps_is_told_how_many_more_and_which_are_left(
    gaps: Callable[..., Path],
) -> None:
    root = gaps("delta::Area", "delta::Edge", "delta::Edge")
    said = red_runs.problems(root, [""], "Fixes delta::Area.")[0]
    assert (
        said.startswith(
            "This push names 1 of the 3 coverage gaps the last verdict of judge_run.py lists, and"
            " it has to close at least 3. Close 2 more before it goes out,"
        ),
        [line for line in said.splitlines() if line.startswith("  ")],
    ) == (True, ["  delta::Edge: 2"])


def test_the_gaps_a_push_closes_are_counted_over_all_its_commits(
    gaps: Callable[..., Path], git: Callable[..., str]
) -> None:
    root = gaps("delta::Area", "delta::Edge")
    git(root, "commit", "--quiet", "--allow-empty", "--message", "Fixes delta::Area.")
    git(root, "commit", "--quiet", "--allow-empty", "--message", "Fixes delta::Edge.")
    assert not red_runs.problems(root, [""], "")


def test_one_name_closes_every_gap_listed_under_it(gaps: Callable[..., Path]) -> None:
    root = gaps(*["delta::Area"] * rules.LEAST_GAPS, "delta::Edge")
    assert not red_runs.problems(root, [""], "Fixes delta::Area.")


@pytest.mark.parametrize(
    ("tier", "told"),
    [
        ("unit", "This push names 1 of the 2 coverage gaps"),
        ("integration", "This push names 1 of the 2 coverage gaps"),
        ("e2e", "without naming a failure of another job"),
    ],
)
def test_a_gap_is_counted_for_a_batch_unless_its_gate_has_to_pass_first(
    record: Callable[..., Path], tier: str, told: str
) -> None:
    root = record([
        {"name": name, "said": f"assert-coverage-{tier}-tests: line 3", "charged": SHA}
        for name in ("delta::Area", "delta::Edge")
    ])
    assert told in red_runs.problems(root, [""], "Fixes delta::Area.")[0]


def test_a_commit_already_on_main_names_nothing_for_a_push(
    red: Path, git: Callable[..., str]
) -> None:
    git(red, "commit", "--quiet", "--allow-empty", "--message", "Mend Suite.First")
    git(red, "push", "--quiet", "origin", "main")
    (red / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(red, "commit", "--quiet", "--all", "--message", "Change it")
    assert "  Suite.First: " in red_runs.problems(red, [""], "")[0]


@pytest.mark.parametrize(
    ("name", "held"),
    [
        ("src/main.cpp", True),
        ("test/src/unit/test_main.cpp", True),
        ("lib/cpp/vector.h", True),
        (".github/workflows/deltahdl.yml", False),
        (".claude/hooks/red_runs.py", False),
        ("README.md", False),
        ("scripts/src/tool.py", False),
    ],
)
def test_only_a_push_that_changes_deltahdl_is_held(
    red: Path, git: Callable[..., str], name: str, held: bool
) -> None:
    git(red, "push", "--quiet", "origin", "main")
    (red / name).parent.mkdir(parents=True, exist_ok=True)
    (red / name).write_text("Changed.\n")
    git(red, "add", "--all")
    git(red, "commit", "--quiet", "--message", "Change it")
    assert bool(red_runs.problems(red, [""], "")) is held


def test_a_push_is_held_when_any_of_its_commits_changes_deltahdl(
    red: Path, git: Callable[..., str]
) -> None:
    (red / "README.md").write_text("Changed.\n")
    git(red, "commit", "--quiet", "--all", "--message", "Change it")
    assert "  Suite.Second: " in red_runs.problems(red, [""], "")[0]


def test_a_file_moved_out_of_deltahdl_holds_the_push(red: Path, git: Callable[..., str]) -> None:
    git(red, "push", "--quiet", "origin", "main")
    git(red, "mv", "src/spare.cpp", "scripts/spare.cpp")
    git(red, "commit", "--quiet", "--message", "Move it")
    assert red_runs.problems(red, [""], "")


def test_a_push_elsewhere_is_not_held(red: Path) -> None:
    assert not red_runs.problems(red, [" origin other", " --tags"], "")


def test_every_push_of_a_command_is_looked_at(red: Path) -> None:
    assert len(red_runs.problems(red, [" origin other", " origin main"], "")) == 1


def test_no_run_is_watched_before_the_first(repository: Path) -> None:
    assert not red_runs.running(repository)


def test_no_run_is_watched_once_the_lock_is_free(repository: Path) -> None:
    (repository / ".git" / red_runs.LOCK).touch()
    assert not red_runs.running(repository)


@pytest.mark.usefixtures("ci_runs")
def test_a_run_is_watched_while_the_lock_is_held(repository: Path) -> None:
    assert red_runs.running(repository)


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize("pushes", [[""], [" origin main"], [" origin other"], ["", " --tags"]])
def test_every_push_waits_while_a_run_is_watched(work: Path, pushes: list[str]) -> None:
    assert red_runs.problems(work, pushes, "") == [f"This push waits. {rules.CI_RULES}"]


@pytest.mark.usefixtures("ci_runs")
def test_a_commit_names_no_failure_while_a_run_is_watched(red: Path) -> None:
    assert not red_runs.commit_problems(red, "Change it")


@pytest.mark.usefixtures("ci_runs")
def test_no_batch_waits_for_the_issues_while_a_run_is_watched(
    owing: Callable[[str], str], repository: Path
) -> None:
    owing("OPEN")
    assert not red_runs.batch_problems(repository)


def test_without_a_record_a_push_goes_through(work: Path) -> None:
    assert not red_runs.problems(work, [""], "")


def test_a_record_that_cannot_be_read_holds_the_push(red: Path) -> None:
    (red / ".git/judge_run.json").write_text("{")
    assert "cannot be read (JSONDecodeError: " in red_runs.problems(red, [""], "")[0]


def test_a_tip_git_does_not_know_is_an_error(red: Path) -> None:
    with pytest.raises(rules.GitFailed, match="nosuch"):
        red_runs.problems(red, [" origin nosuch:main"], "")
