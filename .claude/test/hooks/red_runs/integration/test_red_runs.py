from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import red_runs
import rules

SPARE = "src/spare.cpp"
GATES = red_runs.EXCEPTED
Runs = Callable[..., None]
BASE = "1\n2\n3\n4\n5\n"
OURS, THEIRS = "one\n2\n3\n4\n5\n", "1\n2\n3\n4\nfive\n"


@pytest.fixture(name="work")
def fixture_work(repository: Path, git: Callable[..., str]) -> Path:
    (repository / "src/spare.cpp").write_text("static int Spare() { return 2; }\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Change it")
    git(repository, "branch", "other")
    return repository


@pytest.fixture(name="put")
def fixture_put(work: Path, git: Callable[..., str]) -> Callable[..., str]:
    def make(message: str, parents: list[str], texts: dict[str, str | None]) -> str:
        for name, text in texts.items():
            (work / name).write_text(text or "")
            if text is None:
                (work / name).unlink()
        git(work, "add", "--all")
        asked = [word for parent in parents for word in ("-p", parent)]
        tree = git(work, "write-tree").strip()
        return git(work, "commit-tree", tree, *asked, "-m", message).strip()

    return make


@pytest.fixture(name="red")
def fixture_red(work: Path, runs: Runs) -> Path:
    runs(("deltahdl.yml", "FAILURE", ("build", "lint")))
    return work


def told_lines(said: list[str]) -> list[str]:
    return [line for told in said for line in told.splitlines() if line.startswith("  ")]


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


@pytest.mark.parametrize(
    ("name", "files"), [("Change it", {"src/spare.cpp"}), ("lint", set())]
)
def test_the_files_of_a_fix_are_those_of_the_commits_that_name_it(
    work: Path, name: str, files: set[str]
) -> None:
    assert red_runs.fixed_files(work, [name]) == files


@pytest.mark.parametrize("name", ["src/na\u00efve.cpp", 'src/a"b.cpp'])
def test_a_commit_of_a_file_whose_name_git_quotes_changes_deltahdl(
    work: Path, git: Callable[..., str], name: str
) -> None:
    (work / name).write_text("int a;\n")
    git(work, "add", "--all")
    git(work, "commit", "--quiet", "--message", "Mend lint")
    changes = red_runs.changes_to_deltahdl(work, ["HEAD"]).values()
    assert (list(changes), red_runs.fixed_files(work, ["lint"])) == (
        ["Mend lint\n", "Change it\n"], {name}
    )


def test_each_commit_is_read_with_its_message_and_its_files(
    work: Path, git: Callable[..., str]
) -> None:
    git(work, "commit", "--quiet", "--allow-empty", "--message", "Say more\n\nIn two parts")
    git(work, "mv", "README.md", "a\nnote.md")
    git(work, "commit", "--quiet", "--message", "Move it")
    sides = ("-p", "HEAD", "-p", "origin/main")
    merge = git(work, "commit-tree", "HEAD^{tree}", *sides, "-m", "Merge it").strip()
    found = red_runs.commits(work, f"origin/main..{merge}")
    assert [(message, names) for _, message, names in found] == [
        ("Merge it\n", []),
        ("Move it\n", ["README.md", "a\nnote.md"]),
        ("Say more\n\nIn two parts\n", []),
        ("Change it\n", ["src/spare.cpp"]),
    ]


@pytest.mark.parametrize(
    ("sides", "merged", "counted"),
    [
        ([BASE, BASE], "own\n", True),
        ([BASE, THEIRS], BASE, True),
        ([OURS, BASE], BASE, True),
        (["here\n", "there\n"], "own\n", True),
        (["here\n", "there\n"], "here\n", True),
        (["here\n", "there\n"], "there\n", True),
        ([OURS, None], OURS, True),
        ([OURS, None], None, True),
        ([None, THEIRS], None, True),
        (["\0here\n", "\0there\n"], "\0here\n", True),
        (["\0here\n", "\0there\n"], "\0there\n", True),
        ([BASE, THEIRS], THEIRS, False),
        ([OURS, THEIRS], "one\n2\n3\n4\nfive\n", False),
        ([BASE, BASE], BASE, False),
        ([BASE, None], None, False),
        ([BASE, BASE, BASE], "own\n", True),
        ([BASE, THEIRS, BASE], BASE, True),
        ([BASE, BASE, BASE], BASE, False),
    ],
)
def test_a_merge_changes_what_it_does_not_hold_as_git_would_merge_it(
    work: Path,
    put: Callable[..., str],
    sides: list[str | None],
    merged: str | None,
    counted: bool,
) -> None:
    start = put("Start again", ["HEAD"], {SPARE: BASE})
    ends = [put(f"Change side {at}", [start], {SPARE: text}) for at, text in enumerate(sides)]
    changes = red_runs.changes_to_deltahdl(work, [put("Merge them", ends, {SPARE: merged})])
    assert ("Merge them\n" in changes.values()) is counted


def test_a_commit_is_read_apart_from_a_merge_that_keeps_its_file_in_a_conflict(
    work: Path, put: Callable[..., str]
) -> None:
    start = put("Start again", ["HEAD"], {SPARE: BASE})
    ours, theirs = put("Keep it", [start], {SPARE: OURS}), put("Delete it", [start], {SPARE: None})
    merge = put("Merge them", [ours, theirs], {SPARE: OURS})
    found = [(message, names) for _, message, names in red_runs.commits(work, f"{start}..{merge}")]
    messages = ("Delete it\n", "Keep it\n", "Merge them\n")
    assert sorted(found) == [(message, [SPARE]) for message in messages]


def test_a_merge_of_three_is_read_once_with_all_that_one_of_them_lacks(
    work: Path, put: Callable[..., str]
) -> None:
    start = put("Start again", ["HEAD"], {SPARE: BASE})
    first = put("Change one", [start], {SPARE: OURS})
    second = put("Change another", [start], {SPARE: BASE, "src/main.cpp": "own\n"})
    both = put("Change both", [start], {SPARE: OURS})
    merge = put("Merge them", [first, second, both], {SPARE: OURS})
    found = red_runs.commits(work, f"{merge}^!")
    assert [names for _, _, names in found] == [["src/main.cpp", SPARE]]


def test_no_commit_is_read_where_there_is_none(work: Path) -> None:
    assert not list(red_runs.commits(work, "HEAD..HEAD"))


@pytest.mark.parametrize("message", ["", "Asked for by the user"])
def test_a_push_that_names_no_failure_is_told_every_one(
    red: Path, git: Callable[..., str], message: str
) -> None:
    sha = git(red, "rev-parse", "origin/main").strip()
    assert told_lines(red_runs.problems(red, [" origin main"], message)) == [
        f"  {name}: it failed in deltahdl.yml at {sha}" for name in ("build", "lint")
    ]


def test_a_push_held_by_a_long_list_is_told_the_first_and_how_many_are_left(
    work: Path, runs: Runs
) -> None:
    names = tuple(f"job-{number}" for number in range(red_runs.SHOWN_NAMES + 5))
    runs(("deltahdl.yml", "FAILURE", names))
    lines = told_lines(red_runs.problems(work, [""], ""))
    assert (len(lines), lines[-1]) == (
        red_runs.SHOWN_NAMES + 1, "  and 5 more, which gh run view shows"
    )


@pytest.mark.parametrize(
    ("run", "told"),
    [
        (("deltahdl.yml", "SUCCESS"), None),
        (
            ("deltahdl.yml", "FAILURE", ("build", GATES[0])),
            f"{rules.RED_RULES} The failures: build.",
        ),
        (
            ("deltahdl.yml", "FAILURE", GATES),
            f"{rules.GAP_RULES} The jobs: {GATES[0]}, {GATES[1]}.",
        ),
    ],
)
def test_the_coverage_gates_are_the_sole_job_only_once_every_other_job_passes(
    work: Path, runs: Runs, run: tuple[Any, ...], told: str | None
) -> None:
    runs(run)
    assert red_runs.sole_job(work) == told


@pytest.mark.parametrize("name", ["build", "lint"])
def test_a_push_whose_change_names_one_failure_goes_through(
    red: Path, git: Callable[..., str], name: str
) -> None:
    git(red, "commit", "--quiet", "--amend", "--message", f"Mend {name}")
    git(red, "commit", "--quiet", "--allow-empty", "--message", "Change nothing")
    assert not red_runs.problems(red, [" origin main"], "")


@pytest.mark.parametrize("message", ["", "Mend build"])
def test_a_change_that_names_no_failure_goes_with_no_fix(
    red: Path, git: Callable[..., str], message: str
) -> None:
    stray = git(red, "rev-parse", "--short", "HEAD").strip()
    (red / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(red, "commit", "--quiet", "--all", "--message", "Mend lint")
    said = red_runs.problems(red, [""], message)[0]
    assert f"without naming a failure of another job: {stray}. The fixes" in said


@pytest.mark.parametrize(
    ("name", "held"),
    [(GATES[0], False), (GATES[1], False), ("assert-coverage-e2e-tests", True), ("lint", True)],
)
def test_only_the_unit_and_integration_coverage_gates_hold_no_push(
    work: Path, runs: Runs, name: str, held: bool
) -> None:
    runs(("deltahdl.yml", "FAILURE", (name,)))
    assert bool(red_runs.problems(work, [""], "")) is held


@pytest.mark.parametrize(
    ("fixed", "left"), [(["build"], ["lint"]), (["build", "lint"], [])]
)
def test_a_failure_whose_fix_is_pushed_holds_no_later_push(
    red: Path, runs: Runs, git: Callable[..., str], fixed: list[str], left: list[str]
) -> None:
    git(red, "commit", "--quiet", "--allow-empty", "--message", f"Mend {' and '.join(fixed)}")
    git(red, "push", "--quiet", "origin", "main")
    (red / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(red, "commit", "--quiet", "--all", "--message", "Change it")
    runs(("deltahdl.yml", "FAILURE", ("build", "lint"), "origin/main~2"))
    sha = git(red, "rev-parse", "origin/main~2").strip()
    assert told_lines(red_runs.problems(red, [""], "")) == [
        f"  {name}: it failed in deltahdl.yml at {sha}" for name in left
    ]


@pytest.mark.parametrize(
    ("pushed", "held"),
    [
        (("Mend lint", "HEAD~1"), False),
        (("Change nothing", "HEAD~1"), True),
        (("Mend lint", "HEAD"), True),
    ],
)
def test_a_fix_is_looked_for_after_the_push_whose_run_showed_the_failure(
    work: Path, runs: Runs, git: Callable[..., str], pushed: tuple[str, str], held: bool
) -> None:
    message, shown = pushed
    git(work, "commit", "--quiet", "--allow-empty", "--message", message)
    git(work, "push", "--quiet", "origin", "main")
    runs(("deltahdl.yml", "FAILURE", ("lint",), shown))
    (work / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(work, "commit", "--quiet", "--all", "--message", "Change it")
    assert bool(red_runs.problems(work, [""], "")) is held


@pytest.mark.parametrize(
    ("message", "held"),
    [("deltahdl took a net for a variable", True), ("Let deltahdl.yml start again", False)],
)
def test_a_run_that_failed_as_a_whole_is_mended_by_a_commit_that_names_its_file(
    work: Path, runs: Runs, git: Callable[..., str], message: str, held: bool
) -> None:
    runs(("deltahdl.yml", "STARTUP_FAILURE"))
    git(work, "commit", "--quiet", "--amend", "--message", message)
    assert bool(red_runs.problems(work, [""], "")) is held


@pytest.mark.parametrize(
    ("name", "held"),
    [
        ("src/main.cpp", True),
        ("test/src/unit/test_main.cpp", True),
        ("lib/cpp/vector.h", True),
        (".github/workflows/notes.yml", False),
        (".claude/hooks/red_runs.py", False),
        ("README.md", False),
        ("scripts/src/tool.py", False),
    ],
)
def test_only_a_push_that_changes_deltahdl_is_held(
    red: Path, runs: Runs, git: Callable[..., str], name: str, held: bool
) -> None:
    git(red, "push", "--quiet", "origin", "main")
    runs(("deltahdl.yml", "FAILURE", ("lint",)))
    (red / name).parent.mkdir(parents=True, exist_ok=True)
    (red / name).write_text("on:\n  workflow_dispatch:\n")
    git(red, "add", "--all")
    git(red, "commit", "--quiet", "--message", "Change it")
    assert bool(red_runs.problems(red, [""], "")) is held


def test_a_push_is_held_when_any_of_its_commits_changes_deltahdl(
    red: Path, git: Callable[..., str]
) -> None:
    (red / "README.md").write_text("Changed.\n")
    git(red, "commit", "--quiet", "--all", "--message", "Change it")
    assert "  lint: " in red_runs.problems(red, [""], "")[0]


@pytest.mark.parametrize(("name", "held"), [("src/main.cpp", True), ("README.md", False)])
def test_a_push_is_held_by_what_its_merge_changes_itself(
    red: Path, git: Callable[..., str], name: str, held: bool
) -> None:
    git(red, "push", "--quiet", "origin", "main")
    git(red, "switch", "--quiet", "other")
    git(red, "commit", "--quiet", "--allow-empty", "--message", "Say more")
    git(red, "switch", "--quiet", "main")
    git(red, "merge", "--quiet", "--no-ff", "--no-commit", "other")
    (red / name).write_text("Changed.\n")
    git(red, "commit", "--quiet", "--all", "--message", "Merge it")
    assert bool(red_runs.problems(red, [""], "")) is held


def test_a_file_moved_out_of_deltahdl_holds_the_push(red: Path, git: Callable[..., str]) -> None:
    git(red, "push", "--quiet", "origin", "main")
    git(red, "mv", "src/spare.cpp", "scripts/spare.cpp")
    git(red, "commit", "--quiet", "--message", "Move it")
    assert red_runs.problems(red, [""], "")


def test_a_push_elsewhere_is_not_held(red: Path) -> None:
    assert not red_runs.problems(red, [" origin other", " --tags"], "")


def test_every_push_of_a_command_is_looked_at(red: Path) -> None:
    assert len(red_runs.problems(red, [" origin other", " origin main"], "")) == 1


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize("pushes", [[""], [" origin main"], ["", " --tags"]])
def test_a_run_without_a_failed_job_holds_no_push_here(work: Path, pushes: list[str]) -> None:
    assert not red_runs.problems(work, pushes, "")


@pytest.mark.usefixtures("github_is_down")
def test_a_push_waits_while_github_does_not_answer(work: Path) -> None:
    assert red_runs.problems(work, [""], "")[0].startswith("GitHub did not say what comes first")


def test_a_tip_git_does_not_know_is_an_error(red: Path) -> None:
    with pytest.raises(rules.GitFailed, match="nosuch"):
        red_runs.problems(red, [" origin nosuch:main"], "")
