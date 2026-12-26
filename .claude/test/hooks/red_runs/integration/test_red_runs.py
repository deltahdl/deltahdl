import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import red_runs
import rules

SPARE = "src/spare.cpp"
BASE = "1\n2\n3\n4\n5\n"
OURS, THEIRS = "one\n2\n3\n4\n5\n", "1\n2\n3\n4\nfive\n"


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
        charged = [{"charged": sha, **stop} for stop in stops]
        (work / ".git/judge_run.json").write_text(json.dumps({"sha": sha, "stops": charged}))
        return work

    return write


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
def fixture_red(record: Callable[..., Path]) -> Path:
    return record([
        {"name": name, "said": "the test failed in a-job"}
        for name in ("Suite.First", "Suite.Second")
    ])


@pytest.fixture(name="note")
def fixture_note(work: Path, git: Callable[..., str]) -> str:
    sha = git(work, "rev-parse", "origin/main").strip()
    path = work / ".git/watched/deltahdl.yml.red"
    path.parent.mkdir()
    path.write_text(json.dumps({"sha": sha, "names": ["lint"]}))
    return sha


@pytest.fixture(name="gaps")
def fixture_gaps(record: Callable[..., Path]) -> Callable[..., Path]:
    def leave(*names: str, others: tuple[str, ...] = ()) -> Path:
        return record([
            {"name": name, "said": f"assert-coverage-unit-tests: line 3 of {name}"}
            for name in names
        ] + [{"name": name, "said": "the test failed in a-job"} for name in others])

    return leave


@pytest.fixture(name="waiting")
def fixture_waiting(record: Callable[..., Path]) -> Callable[..., Path]:
    def leave(*held: str) -> Path:
        waits = {"delta::Area": {"#5": ["needs decision"]}, **dict.fromkeys(held, {})}
        return record([
            {"name": name, "said": "the test failed in a-job", "waits": by}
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


@pytest.mark.parametrize(
    ("name", "files"), [("Change it", {"src/spare.cpp"}), ("Suite.First", set())]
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
    git(work, "commit", "--quiet", "--message", "Mend Suite.First")
    changes = red_runs.changes_to_deltahdl(work, ["HEAD"]).values()
    assert (list(changes), red_runs.fixed_files(work, ["Suite.First"])) == (
        ["Mend Suite.First\n", "Change it\n"], {name}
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


def test_a_record_is_the_same_one_in_every_worktree(
    work: Path, git: Callable[..., str], tmp_path: Path
) -> None:
    git(work, "worktree", "add", "--quiet", str(tmp_path / "tree"), "other")
    places = [red_runs.record_path(root).resolve() for root in (tmp_path / "tree", work)]
    assert places == [(work / ".git/judge_run.json").resolve()] * 2


@pytest.mark.parametrize("message", ["", "Asked for by the user"])
def test_a_push_that_names_no_failure_is_told_every_one(
    red: Path, git: Callable[..., str], message: str
) -> None:
    charged = git(red, "rev-parse", "origin/main").strip()
    said = "\n".join(red_runs.problems(red, [" origin main"], message))
    assert [line for line in said.splitlines() if line.startswith("  ")] == [
        f"  {name}: the test failed in a-job (charged to {charged})"
        for name in ("Suite.First", "Suite.Second")
    ]


def test_a_push_held_by_a_long_list_is_told_the_first_and_where_the_rest_are(
    gaps: Callable[..., Path]
) -> None:
    root = gaps(others=tuple(functions(red_runs.SHOWN_NAMES + 5)))
    said = red_runs.problems(root, [""], "")[0].splitlines()
    listed = [line for line in said if line.startswith("  ")]
    assert (len(listed), listed[-1]) == (
        red_runs.SHOWN_NAMES + 1,
        f"  and 5 more, every one under stops in {red_runs.record_path(root)}",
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
        {"name": f"Suite.Case{number}", "said": "it failed", "charged": "a push"}
        for number in [*range(red_runs.SHOWN_NAMES + 2), 0]
    ]
    path.write_text(json.dumps({"stops": stops}))
    assert (red_runs.sole_job(work) or "").endswith(
        f"Suite.Case11 and 2 more, every one under stops in {red_runs.record_path(work)}."
    )


@pytest.mark.parametrize(
    ("held", "push", "refused"),
    [
        (["delta::Edge"], ([], "Fixes delta::Area."), False),
        (["delta::Edge"], (["needs decision"], "Fixes delta::Area."), True),
        (["delta::Edge"], (["needs decision"], "Fixes delta::Edge."), False),
        ([], (["needs decision"], "Change it"), False),
        ([], (["later"], "Change it"), True),
    ],
)
def test_a_failure_that_waits_on_a_skipped_issue_holds_no_push(
    waiting: Callable[..., Path],
    git: Callable[..., str],
    held: list[str],
    push: tuple[list[str], str],
    refused: bool,
) -> None:
    root = waiting(*held)
    skipped, message = push
    git(root, "commit", "--quiet", "--amend", "--message", message)
    assert bool(red_runs.problems(root, [""], "", frozenset(skipped))) is refused


def test_a_refusal_names_the_failures_left_out_of_it(waiting: Callable[..., Path]) -> None:
    root = waiting("delta::Edge", "delta::Side")
    said = red_runs.problems(root, [""], "", frozenset(["needs decision"]))[0]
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
def test_a_push_closes_no_gap_until_every_other_job_passes(
    gaps: Callable[..., Path], git: Callable[..., str], name: str
) -> None:
    root = gaps("delta::Area", others=("Suite.First",))
    git(root, "commit", "--quiet", "--amend", "--message", f"Mend {name}")
    charged = git(root, "rev-parse", "origin/main").strip()
    said = "\n".join(red_runs.problems(root, [""], ""))
    assert [line for line in said.splitlines() if line.startswith("  ")] == (
        [f"  Suite.First: the test failed in a-job (charged to {charged})"]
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


def test_the_next_batch_begins_once_the_last_push_is_judged(
    owing: Callable[[str], str], repository: Path
) -> None:
    owing("OPEN")
    assert not red_runs.batch_problems(repository)


@pytest.mark.parametrize(
    "held",
    [
        lambda root: red_runs.batch_problems(root)[0],
        red_runs.sole_job,
    ],
)
def test_the_next_batch_waits_for_the_verdict_of_the_last_push(
    unjudged: str, repository: Path, held: Callable[[Path], str]
) -> None:
    assert f"judge_run.py {unjudged} first" in held(repository)


@pytest.mark.usefixtures("unjudged")
def test_a_push_goes_out_before_the_last_one_is_judged(
    repository: Path, git: Callable[..., str]
) -> None:
    (repository / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Test Area")
    assert not red_runs.problems(repository, [""], "")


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


@pytest.mark.parametrize("message", ["", "Fixes delta::Box0."])
def test_a_push_goes_out_with_fewer_gaps_than_a_batch_works_towards(
    gaps: Callable[..., Path], message: str
) -> None:
    assert not red_runs.problems(gaps(*functions(3)), [""], message)


@pytest.mark.parametrize(
    ("listed", "closed", "told"),
    [
        (rules.GAP_AIM + 5, rules.GAP_AIM - 1, True),
        (rules.GAP_AIM + 5, rules.GAP_AIM, False),
        (3, 2, True),
        (3, 3, False),
    ],
)
def test_a_push_short_of_the_aim_is_told_so_and_no_other(
    gaps: Callable[..., Path], listed: int, closed: int, told: bool
) -> None:
    root = gaps(*functions(listed))
    message = "\n".join(f"Fixes {name}." for name in functions(closed))
    assert bool(red_runs.short_of_the_aim(root, [""], message)) is told


def test_a_push_short_of_the_aim_is_told_how_far_it_gets(gaps: Callable[..., Path]) -> None:
    root = gaps("delta::Area", "delta::Edge", "delta::Edge")
    assert red_runs.short_of_the_aim(root, [""], "Fixes delta::Area.")[0].startswith(
        "This push names 1 of the 3 coverage gaps the last verdict of judge_run.py lists, short of"
        " the 3 a batch works towards. It is not refused:"
    )


def test_the_gaps_a_push_closes_are_counted_over_all_its_commits(
    gaps: Callable[..., Path], git: Callable[..., str]
) -> None:
    root = gaps("delta::Area", "delta::Edge")
    git(root, "commit", "--quiet", "--allow-empty", "--message", "Fixes delta::Area.")
    git(root, "commit", "--quiet", "--allow-empty", "--message", "Fixes delta::Edge.")
    assert not red_runs.short_of_the_aim(root, [""], "")


def test_one_name_closes_every_gap_listed_under_it(gaps: Callable[..., Path]) -> None:
    root = gaps(*["delta::Area"] * rules.GAP_AIM, "delta::Edge")
    assert not red_runs.short_of_the_aim(root, [""], "Fixes delta::Area.")


def test_a_push_that_leaves_deltahdl_as_it_is_aims_at_no_gap(gaps: Callable[..., Path]) -> None:
    assert not red_runs.short_of_the_aim(gaps("delta::Area"), [" origin other"], "")


@pytest.mark.parametrize(("tier", "counted"), [("unit", 1), ("integration", 1), ("e2e", 0)])
def test_a_gap_is_counted_for_a_batch_unless_its_gate_has_to_pass_first(
    record: Callable[..., Path], tier: str, counted: int
) -> None:
    root = record([
        {"name": name, "said": f"assert-coverage-{tier}-tests: line 3"}
        for name in ("delta::Area", "delta::Edge")
    ])
    assert len(red_runs.short_of_the_aim(root, [""], "Fixes delta::Area.")) == counted


@pytest.mark.parametrize(
    ("fixed", "left"),
    [(["Suite.First"], ["Suite.Second"]), (["Suite.First", "Suite.Second"], [])],
)
def test_a_failure_whose_fix_is_pushed_holds_no_later_push(
    red: Path, git: Callable[..., str], fixed: list[str], left: list[str]
) -> None:
    charged = git(red, "rev-parse", "origin/main").strip()
    git(red, "commit", "--quiet", "--allow-empty", "--message", f"Mend {' and '.join(fixed)}")
    git(red, "push", "--quiet", "origin", "main")
    (red / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(red, "commit", "--quiet", "--all", "--message", "Change it")
    said = "\n".join(red_runs.problems(red, [""], ""))
    assert [line for line in said.splitlines() if line.startswith("  ")] == [
        f"  {name}: the test failed in a-job (charged to {charged})" for name in left
    ]


@pytest.mark.parametrize(
    ("message", "shown", "held"),
    [
        ("Mend Suite.Case", "HEAD~1", False),
        ("Change nothing", "HEAD~1", True),
        ("Mend Suite.Case", "HEAD", True),
    ],
)
def test_a_fix_is_looked_for_after_the_push_whose_run_showed_the_failure(
    red: Path, git: Callable[..., str], message: str, shown: str, held: bool
) -> None:
    git(red, "commit", "--quiet", "--allow-empty", "--message", message)
    git(red, "push", "--quiet", "origin", "main")
    judged, charged = git(red, "rev-parse", "origin/main", shown).split()
    stop = {"name": "Suite.Case", "said": "it failed", "charged": charged}
    (red / ".git/judge_run.json").write_text(json.dumps({"sha": judged, "stops": [stop]}))
    (red / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(red, "commit", "--quiet", "--all", "--message", "Change it")
    assert bool(red_runs.problems(red, [""], "")) is held


@pytest.mark.parametrize(
    ("message", "held"),
    [("deltahdl took a net for a variable", True), ("Let deltahdl.yml start again", False)],
)
def test_a_run_that_failed_as_a_whole_is_mended_by_a_commit_that_names_its_file(
    record: Callable[..., Path], git: Callable[..., str], message: str, held: bool
) -> None:
    root = record([{"name": "deltahdl.yml", "said": "its run lists no failed job"}])
    git(root, "commit", "--quiet", "--amend", "--message", message)
    itself = bool(red_runs.problems(root, [""], ""))
    git(root, "push", "--quiet", "origin", "main")
    (root / "src/main.cpp").write_text("int main() { return 1; }\n")
    git(root, "commit", "--quiet", "--all", "--message", "Change it")
    assert [itself, bool(red_runs.problems(root, [""], ""))] == [held, held]


def test_a_failure_charged_to_no_push_holds_one_that_names_no_fix(
    record: Callable[..., Path]
) -> None:
    gap = {"name": "delta::Area", "said": "assert-coverage-e2e-tests: line 3"}
    root = record([{**gap, "charged": "an earlier push"}])
    assert "  delta::Area: " in red_runs.problems(root, [""], "")[0]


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
    (red / name).write_text("on:\n  workflow_dispatch:\n")
    git(red, "add", "--all")
    git(red, "commit", "--quiet", "--message", "Change it")
    assert bool(red_runs.problems(red, [""], "")) is held


def test_a_push_is_held_when_any_of_its_commits_changes_deltahdl(
    red: Path, git: Callable[..., str]
) -> None:
    (red / "README.md").write_text("Changed.\n")
    git(red, "commit", "--quiet", "--all", "--message", "Change it")
    assert "  Suite.Second: " in red_runs.problems(red, [""], "")[0]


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


def test_no_run_is_watched_before_the_first(repository: Path) -> None:
    assert not red_runs.running(repository)


def test_no_run_is_watched_once_the_lock_is_free(repository: Path) -> None:
    (repository / ".git" / red_runs.LOCK).touch()
    assert not red_runs.running(repository)


@pytest.mark.usefixtures("ci_runs")
def test_a_run_is_watched_while_the_lock_is_held(repository: Path) -> None:
    assert red_runs.running(repository)


@pytest.mark.usefixtures("ci_runs")
def test_the_watch_of_another_workflow_is_no_run_of_deltahdl_yml(repository: Path) -> None:
    assert not red_runs.deltahdl_runs(repository)


@pytest.mark.usefixtures("deltahdl_runs")
def test_deltahdl_yml_runs_while_its_own_lock_is_held(repository: Path) -> None:
    assert red_runs.deltahdl_runs(repository)


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize("pushes", [[""], [" origin main"], ["", " --tags"]])
def test_a_push_that_changes_deltahdl_goes_out_while_a_run_is_watched(
    work: Path, pushes: list[str]
) -> None:
    assert not red_runs.problems(work, pushes, "")


@pytest.mark.usefixtures("ci_runs")
def test_a_job_that_failed_in_the_watched_run_holds_a_push_without_its_fix(
    work: Path, note: str
) -> None:
    said = red_runs.problems(work, [""], "")[0].splitlines()
    assert said[1] == f"  lint: it failed in the run of deltahdl (charged to {note})"


@pytest.mark.usefixtures("ci_runs", "note")
def test_the_fix_of_a_job_that_failed_goes_out_while_its_run_is_watched(
    work: Path, git: Callable[..., str]
) -> None:
    git(work, "commit", "--quiet", "--amend", "--message", "Mend lint")
    assert not red_runs.problems(work, [""], "")


@pytest.mark.usefixtures("note")
def test_the_verdict_replaces_what_the_watch_of_its_run_noted(work: Path) -> None:
    assert not red_runs.problems(work, [""], "")


@pytest.mark.usefixtures("unjudged", "ci_runs")
def test_no_batch_waits_for_a_verdict_while_its_run_is_watched(repository: Path) -> None:
    assert not red_runs.batch_problems(repository)


def test_without_a_record_a_push_goes_through(work: Path) -> None:
    assert not red_runs.problems(work, [""], "")


def test_a_record_that_cannot_be_read_holds_the_push(red: Path) -> None:
    (red / ".git/judge_run.json").write_text("{")
    assert "cannot be read (JSONDecodeError: " in red_runs.problems(red, [""], "")[0]


def test_a_tip_git_does_not_know_is_an_error(red: Path) -> None:
    with pytest.raises(rules.GitFailed, match="nosuch"):
        red_runs.problems(red, [" origin nosuch:main"], "")
