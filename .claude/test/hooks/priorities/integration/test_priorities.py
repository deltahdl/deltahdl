import json
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import rules

MAIN = "src/main.cpp"
SPARE = "src/spare.cpp"
WORK = "python3 .claude/scripts/lrm.py work"
MINE = f"{WORK} --for 'task 1' 6.18"
OUTSIDE = "Work outside src/, lib/cpp/ and test/src/ comes first, and this is open: "
FAILS = "What fails in deltahdl.yml comes before tasks and autopilot, and this fails: "
HOOKS = (
    "The open issues labelled 'hooks' come before new work on deltahdl, whether or not they are"
    " started, and these are open: #7, #9."
)
BARE = "The open issues without a label come before any other task, and these are open: #30, #31."
TASKS = "The tasks in the task list come before autopilot, and these are open: "
STARTED = "What is started is finished before anything new"
PUSH = "All of that is committed, so push it now"
COMMIT = "git commit --allow-empty -m 'Change nothing'"


@pytest.fixture(name="ask")
def fixture_ask(
    answer: Callable[..., dict[str, Any]],
    repository: Path,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    on_github: Callable[..., None],
) -> Callable[..., str]:
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    on_github()

    def run(tool: str, given: str, **more: Any) -> str:
        key = {"Bash": "command", "Agent": "prompt", "NotebookEdit": "notebook_path"}
        event = {
            "scratchpad_dir": str(tmp_path / "scratch"),
            "tool_name": tool,
            "tool_input": {key.get(tool, "file_path"): given.replace("{root}", str(repository))},
            **more,
        }
        said = answer("priorities.py", event)
        told = said.get("additionalContext")
        return f"told: {told}" if told else str(said.get("permissionDecisionReason", ""))

    return run


@pytest.fixture(name="red")
def fixture_red(runs: Callable[..., None]) -> Callable[..., None]:
    def leave(*names: str, workflow: str = "deltahdl.yml", shown: str = "origin/main") -> None:
        runs((workflow, "FAILURE" if names else "SUCCESS", names, shown))

    return leave


@pytest.fixture()
def begun(listed: Callable[..., None]) -> None:
    listed(1, "Look around")


@pytest.fixture()
def changed(repository: Path, git: Callable[..., str]) -> None:
    (repository / MAIN).write_text("int main() { return 1; }\n")
    git(repository, "add", MAIN)


@pytest.fixture(name="commit")
def fixture_commit(repository: Path, git: Callable[..., str]) -> Callable[..., None]:
    def make(name: str, message: str, push: bool = False) -> None:
        (repository / name).parent.mkdir(parents=True, exist_ok=True)
        (repository / name).write_text("name: notes\non:\n  push:\n")
        git(repository, "add", "--all")
        git(repository, "commit", "--quiet", "--message", message)
        if push:
            git(repository, "push", "--quiet", "origin", "main")

    return make


@pytest.fixture(name="ask_to_commit")
def fixture_ask_to_commit(
    ask: Callable[..., str], on_github: Callable[..., None], repository: Path,
    git: Callable[..., str],
) -> Callable[[str], str]:
    def run(lines: str) -> str:
        on_github(started=[5])
        (repository / MAIN).write_text("int main() { return 1; }\n")
        git(repository, "add", MAIN)
        return ask("Bash", f"git commit -m 'Mend it\n\n{lines}'")

    return run


@pytest.fixture(name="leave_open")
def fixture_leave_open(
    red: Callable[..., None], listed: Callable[..., None], repository: Path
) -> Callable[[str], None]:
    def leave(kinds: str) -> None:
        red(*(["lint-src"] if "failure" in kinds else []))
        listed(3, "Mend #70 and #71", "in_progress" if "task" in kinds else "completed")
        if "file" in kinds:
            (repository / "README.md").write_text("Changed.\n")

    return leave


@pytest.mark.parametrize(
    ("kinds", "expected"),
    [
        ("file, failure, task", f"{OUTSIDE}README.md."),
        ("failure, task", f"{FAILS}lint-src."),
        ("task", f"{TASKS}task 3 #70 #71."),
        ("", "The task list is empty."),
    ],
)
def test_the_first_level_with_open_work_holds_back_the_rest(
    ask: Callable[..., str], leave_open: Callable[[str], None], kinds: str, expected: str
) -> None:
    leave_open(kinds)
    assert ask("Bash", f"{WORK} 6.18").startswith(expected)


@pytest.mark.parametrize(
    ("kinds", "expected"),
    [("file, failure, task", f"{OUTSIDE}README.md."), ("failure, task", HOOKS), ("task", HOOKS)],
)
def test_an_issue_about_the_hooks_comes_before_new_work_on_deltahdl(
    ask: Callable[..., str], leave_open: Callable[[str], None], on_github: Callable[..., None],
    kinds: str, expected: str,
) -> None:
    leave_open(kinds)
    on_github(7, 9)
    asked = [("Bash", f"{WORK} --for 70 6.18"), ("Edit", f"{{root}}/{MAIN}"),
             ("Agent", f"For #70, read {MAIN}")]
    assert [ask(*each).startswith(expected) for each in asked] == [True] * len(asked)


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize("committed", [False, True])
def test_a_change_of_deltahdl_not_pushed_yet_is_finished_before_an_issue_about_the_hooks(
    ask: Callable[..., str], commit: Callable[..., None], on_github: Callable[..., None],
    repository: Path, committed: bool,
) -> None:
    on_github(7, 9)
    (repository / MAIN).write_text("int main() { return 1; }\n")
    if committed:
        commit(MAIN, "Change it")
    assert ask("Bash", MINE) == ""


@pytest.mark.usefixtures("begun")
def test_an_issue_about_the_hooks_holds_back_no_reading_and_no_work_on_the_hooks(
    ask: Callable[..., str], on_github: Callable[..., None]
) -> None:
    on_github(7, 9)
    asked = [("Read", f"{{root}}/{MAIN}"), ("Bash", f"cat {MAIN}"),
             ("Edit", "{root}/.claude/hooks/rules.py"), ("Bash", COMMIT)]
    assert [ask(*each) for each in asked] == [""] * len(asked)


@pytest.mark.usefixtures("changed")
@pytest.mark.parametrize("name", ["lint-src", "lint-tests"])
def test_work_on_deltahdl_names_the_failure_it_is_for(
    ask: Callable[..., str], red: Callable[..., None], listed: Callable[..., None], name: str
) -> None:
    red("lint-src")
    listed(1, "Mend what fails", about="lint-src")
    asked = [
        ("Bash", f"{WORK} --for {name} 6.18"),
        ("Edit", f"{{root}}/{MAIN}"),
        ("NotebookEdit", f"{{root}}/{MAIN}"),
        ("Bash", f"git commit -m 'Mend {name}'"),
        ("Agent", f"For {name}, find every caller in {{root}}/src"),
    ]
    told = [ask(*each) for each in asked]
    waits = ["names none of them, so it waits" in said for said in told]
    assert (waits, any(told)) == ([name == "lint-tests"] * len(asked), name == "lint-tests")


def test_an_edit_that_names_a_source_file_in_other_letter_case_is_work_on_deltahdl(
    ask: Callable[..., str],
    red: Callable[..., None],
    listed: Callable[..., None],
    other_source: str,
) -> None:
    red("lint-src")
    listed(1, "Mend what fails", about="lint-src")
    assert "names none of them, so it waits" in ask("Edit", f"{{root}}/{other_source}")


@pytest.mark.parametrize("name", ["70", "'task 3'", "72"])
def test_work_on_deltahdl_names_an_open_task_or_its_issue(
    ask: Callable[..., str], listed: Callable[..., None], name: str
) -> None:
    listed(3, "Mend #70")
    listed(4, "Mend #72", "completed")
    assert bool(ask("Bash", f"{WORK} --for {name} 6.18")) is (name == "72")


@pytest.mark.parametrize(
    ("asked", "expected"),
    [(("5", [5]), ""), (("70", [5]), STARTED), (("5", []), TASKS), (("70", []), "")],
)
def test_started_work_is_finished_before_a_task_is_begun(
    ask: Callable[..., str], listed: Callable[..., None], on_github: Callable[..., None],
    asked: tuple[str, list[int]], expected: str,
) -> None:
    name, started = asked
    on_github(started=started)
    listed(3, "Mend #70", about="After #5")
    said = ask("Bash", f"{WORK} --for {name} 6.18")
    assert (said.startswith(expected), bool(said)) == (True, bool(expected))


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("lines", "expected"),
    [
        ("Refs #5", ""),
        ("Refs #5\nRefs #70", "This commit names #70, which is neither started"),
        ("Refs #70", "This commit names #70, which is neither started"),
        ("", "This commit names none of them, so it waits."),
    ],
)
def test_a_commit_names_started_work_and_nothing_else(
    ask_to_commit: Callable[[str], str], lines: str, expected: str
) -> None:
    said = ask_to_commit(lines)
    assert (expected in said, bool(said)) == (True, bool(expected))


@pytest.mark.parametrize(
    ("subject", "status", "expected"),
    [
        ("Mend #5 and #70", "in_progress", ""),
        ("Mend #70", "in_progress", "This commit names #70, which is neither started"),
        ("Mend #5 and #70", "pending", "This commit names #70, which is neither started"),
    ],
)
def test_a_problem_found_along_the_way_is_worked_beside_a_started_issue(
    ask_to_commit: Callable[[str], str], listed: Callable[..., None], subject: str, status: str,
    expected: str,
) -> None:
    listed(1, subject, status)
    said = ask_to_commit("Refs #70")
    assert (expected in said, bool(said)) == (True, bool(expected))


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("arguments", "expected"),
    [
        ("-a -m 'Mend it'", "This commit names none of them"),
        ("-am 'Mend it'", "This commit names none of them"),
        ("--all -m 'Mend it'", "This commit names none of them"),
        (f"-m 'Mend it' {MAIN}", "This commit names none of them"),
        (f"-m 'Mend it' -- {MAIN}", "This commit names none of them"),
        (f"-m 'Mend it' -i {MAIN}", "This commit names none of them"),
        (f"--include {MAIN} -m 'Mend it'", "This commit names none of them"),
        (f"-o {MAIN} -m 'Mend it'", "This commit names none of them"),
        (f"--only {MAIN} -m 'Mend it'", "This commit names none of them"),
        ("-m 'Mend it' src", "This commit names none of them"),
        ("-m 'Mend it' .", "This commit names none of them"),
        ("-m 'Mend it' $F", "The hook cannot tell which files ${F} names in git commit"),
        ("-am 'Mend lint-src'", ""),
        ("-m 'Mend it' README.md", ""),
        ("-m 'Mend it'", ""),
    ],
)
def test_a_commit_is_held_by_the_files_it_takes_in_as_it_runs(
    ask: Callable[..., str], red: Callable[..., None], repository: Path, arguments: str,
    expected: str,
) -> None:
    red("lint-src")
    (repository / MAIN).write_text("int main() { return 1; }\n")
    said = ask("Bash", f"git commit {arguments}").removeprefix(f"{FAILS}lint-src. ")
    assert (said.startswith(expected), bool(said)) == (True, bool(expected))


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("rm -r src; git commit -am 'Mend it'", "This commit names none of them"),
        ("cp -r /away src; git add src; git commit -m 'Mend it'", "This commit names none of them"),
        ("rm $F; git commit -am 'Mend it'", "The hook cannot tell which files this command writes"),
        ("git apply /no; git commit -am a", "The hook cannot tell which files this command writes"),
        ("rm -r docs; git commit -am 'Mend it'", ""),
    ],
)
def test_a_commit_is_held_by_the_files_its_own_command_writes(
    ask: Callable[..., str], red: Callable[..., None], command: str, expected: str
) -> None:
    red("lint-src")
    said = ask("Bash", command).removeprefix(f"{FAILS}lint-src. ")
    assert (said.startswith(expected), bool(said)) == (True, bool(expected))


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize("command", [f"rm --quiet {SPARE}", f"mv {SPARE} spare.cpp"])
def test_a_commit_that_takes_a_source_file_away_is_held(
    ask: Callable[..., str], red: Callable[..., None], repository: Path, git: Callable[..., str],
    command: str,
) -> None:
    red("lint-src")
    git(repository, *command.split())
    assert "This commit " in ask("Bash", "git commit -m 'Drop it'")


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize("command", [f"rm {SPARE}", f"mv {SPARE} spare.cpp", "reset --soft HEAD~1"])
def test_a_commit_after_a_command_that_may_stage_something_is_refused(
    ask: Callable[..., str], commit: Callable[..., None], command: str
) -> None:
    commit("README.md", "Say more", push=True)
    told = f"The hook cannot tell what git {command.split()[0]} leaves staged"
    assert ask("Bash", f"git {command} && git commit -m 'Say more'").startswith(told)


@pytest.mark.usefixtures("begun", "changed")
@pytest.mark.parametrize(
    ("command", "held"),
    [
        ("git commit -F {}/message.txt", False),
        ("S={}; git commit -F $S/message.txt", False),
        ("echo 'Mend it' > {}/message.txt; git commit -F {}/message.txt", True),
    ],
)
def test_a_commit_is_held_by_the_message_it_will_have(
    ask: Callable[..., str], red: Callable[..., None], tmp_path: Path, command: str, held: bool
) -> None:
    red("lint-src")
    (tmp_path / "message.txt").write_text("Mend lint-src\n")
    assert bool(ask("Bash", command.replace("{}", str(tmp_path)))) is held


@pytest.fixture(name="amend")
def fixture_amend(
    ask: Callable[..., str], red: Callable[..., None], commit: Callable[..., None]
) -> Callable[[str, str, str], str]:
    def run(name: str, message: str, arguments: str) -> str:
        red("lint-src")
        commit(name, message)
        return ask("Bash", f"git commit --amend {arguments}")

    return run


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("name", "message", "arguments", "held"),
    [
        (MAIN, "Mend it", "--no-edit", True),
        (MAIN, "Mend it", "-m 'Mend lint-src'", False),
        (MAIN, "Mend lint-src", "", False),
        (MAIN, "Mend lint-src", "-m 'Mend it'", True),
        ("README.md", "Mend it", "", False),
    ],
)
def test_an_amended_commit_is_held_as_the_one_it_replaces(
    amend: Callable[[str, str, str], str], name: str, message: str, arguments: str, held: bool
) -> None:
    assert bool(amend(name, message, arguments)) is held


@pytest.mark.usefixtures("begun", "changed")
@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("A=1 git commit -m a", True),
        ("{ git commit -m a; }", True),
        ("git --no-pager commit -m a", True),
        ("bash -c 'git commit -m a'", True),
        ("grep 'a\\|git commit' README.md", False),
    ],
)
def test_a_commit_is_held_wherever_it_stands_in_a_command(
    ask: Callable[..., str], red: Callable[..., None], command: str, expected: bool
) -> None:
    red("lint-src")
    assert ("This commit names none of them" in ask("Bash", command)) is expected


def test_the_issue_autopilot_was_started_for_is_worked_at_once(
    ask: Callable[..., str], on_github: Callable[..., None], tmp_path: Path,
    listed: Callable[..., None],
) -> None:
    on_github(started=[5])
    listed(3, "Mend #90")
    (tmp_path / "scratch").mkdir()
    state = {"form": "byissue", "group": [90, 91]}
    (tmp_path / "scratch/autopilot.json").write_text(json.dumps(state))
    told = [bool(ask("Bash", f"{WORK} --for {name} 6.18")) for name in ("90", "91")]
    assert told == [False, True]


def test_a_fix_that_waits_for_its_run_finishes_nothing(
    ask: Callable[..., str], listed: Callable[..., None], on_github: Callable[..., None],
    commit: Callable[..., None],
) -> None:
    on_github(started=[5])
    commit(MAIN, "Mend the rest of it\n\nRefs #5", push=True)
    listed(3, "Mend #70", about="After #5")
    told = [ask("Bash", f"{WORK} --for {name} 6.18") for name in ("5", "70")]
    assert [said.partition(",")[0] for said in told] == ["", STARTED]


def test_work_waits_when_github_does_not_say_what_is_finished(
    ask: Callable[..., str], program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch
) -> None:
    program("gh", "sys.exit('no network')")
    monkeypatch.setattr(time, "sleep", lambda seconds: None)
    told = [ask("Bash", f"{WORK} --for 5 6.18"), ask("Read", f"{{root}}/{MAIN}")]
    assert (told[0].startswith("GitHub did not say"), told[1]) == (True, "")


def test_no_work_on_deltahdl_is_done_beside_work_outside_it(
    ask: Callable[..., str], red: Callable[..., None], repository: Path
) -> None:
    red("lint-src")
    (repository / "README.md").write_text("Changed.\n")
    assert ask("Bash", f"{WORK} --for lint-src 6.18").endswith(
        "This declaration is work on deltahdl, so it waits until that is finished, committed and"
        " pushed."
    )


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("workflow", "name", "expected"),
    [
        (
            "deltahdl.yml",
            "assert-coverage-integration-tests",
            f"{FAILS}assert-coverage-integration-tests.",
        ),
        ("claude_hooks.yml", "test-rules", f"{OUTSIDE}test-rules."),
        ("deltahdl.yml", "assert-coverage-unit-tests", ""),
    ],
)
def test_each_failure_belongs_to_a_level(
    ask: Callable[..., str], red: Callable[..., None], workflow: str, name: str, expected: str
) -> None:
    red(name, workflow=workflow)
    told = ask("Bash", MINE)
    assert (told.startswith(expected), bool(told)) == (True, bool(expected))


@pytest.mark.usefixtures("begun")
def test_a_failure_whose_fix_is_pushed_holds_nothing_back(
    ask: Callable[..., str], red: Callable[..., None], commit: Callable[..., None]
) -> None:
    red("lint-src", "lint-tests")
    commit(MAIN, "Mend lint-src and lint-tests", push=True)
    assert ask("Bash", MINE) == ""


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("message", "expected"), [("Mend lint-src", ""), ("Change it", f"{FAILS}lint-src.")]
)
def test_a_fix_the_push_judged_last_already_had_holds_nothing_back(
    ask: Callable[..., str], red: Callable[..., None], commit: Callable[..., None],
    message: str, expected: str,
) -> None:
    commit(MAIN, message, push=True)
    red("lint-src", shown="origin/main~1")
    said = ask("Bash", MINE)
    assert (said.startswith(expected), bool(said)) == (True, bool(expected))


@pytest.mark.parametrize(
    ("asked", "refused"),
    [
        (("Read", f"{{root}}/{SPARE}"), True),
        (("Read", f"{{root}}/{MAIN}"), False),
        (("Bash", f"cat {SPARE}"), True),
        (("Bash", f"cat {{root}}/{MAIN}"), False),
        (("Bash", "python3 .claude/scripts/lrm.py show 6.18"), True),
        (("Bash", f"{WORK} 6.18"), True),
        (("Bash", "git push origin main"), False),
    ],
)
def test_a_written_fix_is_pushed_before_anything_else_is_read(
    ask: Callable[..., str], red: Callable[..., None], commit: Callable[..., None],
    asked: tuple[str, str], refused: bool,
) -> None:
    red("lint-src")
    commit(MAIN, "Mend lint-src")
    said = ask(*asked)
    assert (PUSH in said and not said.startswith("told: ")) is refused


def test_a_written_fix_is_pushed_while_another_run_goes_on_as_well(
    ask: Callable[..., str], runs: Callable[..., None], commit: Callable[..., None]
) -> None:
    runs(("claude_hooks.yml", None), ("deltahdl.yml", "FAILURE", ("lint-src",)))
    commit(MAIN, "Mend lint-src")
    assert PUSH in ask("Read", f"{{root}}/{SPARE}")


@pytest.mark.parametrize(
    ("workflow", "expected"),
    [("deltahdl.yml", f"{FAILS}lint."), ("claude_hooks.yml", f"{OUTSIDE}lint.")],
)
def test_a_job_that_failed_counts_before_its_run_has_ended(
    ask: Callable[..., str], runs: Callable[..., None], workflow: str, expected: str
) -> None:
    runs((workflow, None, ("lint", "lint")))
    assert ask("Bash", f"{WORK} 6.18").startswith(expected)


@pytest.mark.usefixtures("tools_run")
@pytest.mark.parametrize(
    ("name", "refused"),
    [
        (".claude/hooks/notes.py", True),
        (".github/workflows/notes.yml", False),
        (".github/actions/notes/action.yml", False),
    ],
)
def test_a_commit_outside_deltahdl_goes_out_first_unless_it_changes_a_workflow(
    ask: Callable[..., str], commit: Callable[..., None], name: str, refused: bool
) -> None:
    commit(name, "Check every push")
    assert (PUSH in ask("Read", f"{{root}}/{MAIN}")) is refused


@pytest.mark.usefixtures("begun")
def test_a_workflow_commit_waits_for_other_work_with_all_it_changes(
    ask: Callable[..., str], commit: Callable[..., None], repository: Path
) -> None:
    (repository / "README.md").write_text("Changed.\n")
    commit(".github/workflows/notes.yml", "Check every push")
    assert ask("Bash", MINE) == ""


@pytest.mark.parametrize(
    ("message", "expected"),
    [("Mend lint", PUSH), ("Check every push", "Read deltahdl now for that alone.")],
)
def test_a_workflow_commit_that_mends_a_failed_run_goes_out_first(
    ask: Callable[..., str], red: Callable[..., None], commit: Callable[..., None],
    message: str, expected: str,
) -> None:
    red("lint", workflow="claude_hooks.yml")
    commit(".github/workflows/notes.yml", message)
    assert expected in ask("Read", f"{{root}}/{MAIN}")


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize("name", [MAIN, "src/na\u00efve.cpp", 'src/a"b.cpp'])
def test_a_commit_of_deltahdl_is_no_work_outside_it(
    ask: Callable[..., str], commit: Callable[..., None], name: str
) -> None:
    commit(name, "Change it")
    assert ask("Bash", MINE) == ""


def test_a_read_is_told_what_comes_first_once_for_each_list_of_failures(
    ask: Callable[..., str], red: Callable[..., None]
) -> None:
    told = []
    for name in ("lint-src", "lint-src", "lint-tests"):
        red(name)
        told.append(ask("Read", f"{{root}}/{MAIN}"))
    assert told == [
        f"told: {FAILS}lint-src. Read deltahdl now for that alone.",
        "",
        f"told: {FAILS}lint-tests. Read deltahdl now for that alone.",
    ]


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("tool", "given"),
    [
        ("Bash", "ls"),
        ("Bash", COMMIT),
        ("Read", "/etc/hosts"),
        ("Edit", "{root}/README.md"),
        ("Agent", "Read the documentation of hooks"),
    ],
)
def test_what_is_no_work_on_deltahdl_is_never_held(
    ask: Callable[..., str], red: Callable[..., None], tool: str, given: str
) -> None:
    red("lint-src")
    assert ask(tool, given) == ""


@pytest.mark.parametrize(
    ("tool", "given", "held"),
    [
        ("Bash", f"cat {MAIN}", False),
        ("Read", f"{{root}}/{MAIN}", False),
        ("Agent", f"Read {MAIN}", False),
        ("Bash", "python3 .claude/scripts/lrm.py show 6.18", False),
        ("Bash", "python3 .claude/scripts/lrm.py work --for 'task 1' 6.18", True),
        ("Edit", f"{{root}}/{MAIN}", True),
    ],
)
def test_an_agent_looks_freely_and_works_in_the_order_the_session_does(
    ask: Callable[..., str], red: Callable[..., None], tool: str, given: str, held: bool
) -> None:
    red("lint-src")
    assert bool(ask(tool, given, agent_id="a1")) is held


@pytest.mark.parametrize(("declarer", "held"), [("a1", False), ("a2", True)])
def test_what_an_agent_declares_its_change_for_counts_for_that_agent_alone(
    ask: Callable[..., str], red: Callable[..., None], listed: Callable[..., None],
    declarer: str, held: bool,
) -> None:
    listed(1, "Mend lint-src")
    red("lint-src")
    ask("Bash", "python3 .claude/scripts/lrm.py work --for lint-src 6.18", agent_id=declarer)
    assert bool(ask("Edit", f"{{root}}/{MAIN}", agent_id="a1")) is held


def test_a_purpose_is_kept_nowhere_without_a_scratchpad(
    ask: Callable[..., str], listed: Callable[..., None]
) -> None:
    listed(3, "Mend #70")
    asked = [("Bash", f"{WORK} --for 70 6.18"), ("Edit", f"{{root}}/{MAIN}")]
    assert [bool(ask(*each, scratchpad_dir="")) for each in asked] == [False, True]


@pytest.mark.parametrize(
    ("started", "after", "expected"),
    [
        ((), (), "One task is worked at a time"),
        ((), (1,), "Work goes on under the first task of the list alone, which is #1"),
        ((2,), (1,), "Work goes on under the first task of the list alone, which is #1"),
        ((1,), (1,), ""),
    ],
)
def test_the_repository_is_changed_under_the_first_task_alone(
    ask: Callable[..., str], listed: Callable[..., None], started: tuple[int, ...],
    after: tuple[int, ...], expected: str,
) -> None:
    for number, waits in ((1, ()), (2, after)):
        listed(number, "Look around", "in_progress" if number in started else "pending", waits)
    asked = [("Edit", "{root}/README.md"), ("NotebookEdit", "{root}/a.ipynb"), ("Bash", COMMIT),
             ("Bash", MINE)]
    told = [ask(*each) for each in asked]
    assert [said[:len(expected) or None] for said in told] == [expected] * len(asked)


@pytest.mark.parametrize(
    ("tool", "given"),
    [
        ("Bash", f"cat {MAIN}"),
        ("Bash", "git push origin main"),
        ("Read", "{root}/README.md"),
        ("Write", "/tmp/notes.txt"),
        ("Agent", f"Read {MAIN}"),
    ],
)
def test_what_changes_nothing_in_the_repository_needs_no_task(
    ask: Callable[..., str], tool: str, given: str
) -> None:
    assert ask(tool, given) == ""


def test_work_is_declared_under_the_task_that_names_it(
    ask: Callable[..., str], listed: Callable[..., None]
) -> None:
    listed(1, "Mend #70")
    listed(2, "Mend #71", "pending", (1,))
    told = [ask("Bash", f"{WORK} --for {name} 6.18") for name in ("70", "71", "'task 2'")]
    assert [said.partition(",")[0] for said in told] == [
        "", "This is work for 71", "This is work for task 2"
    ]


@pytest.mark.usefixtures("changed")
def test_a_change_is_declared_again_once_another_task_is_in_progress(
    ask: Callable[..., str], listed: Callable[..., None]
) -> None:
    listed(1, "Mend #70")
    ask("Bash", f"{WORK} --for 70 6.18")
    listed(1, "Mend #70", "completed")
    listed(2, "Mend the rest of #70")
    asked = [("Edit", f"{{root}}/{MAIN}"),
             ("Bash", "git commit -m 'Mend it\n\nRefs #70'")]
    told = [ask(*each).partition(",")[0] for each in asked]
    assert told == ["What is declared belongs to another task than #2"] * len(asked)


@pytest.fixture(name="start")
def fixture_start(
    answer: Callable[..., dict[str, Any]], listed: Callable[..., None]
) -> Callable[..., str]:
    def run(subject: str, about: str = "", **more: Any) -> str:
        listed(4, subject, "pending", about=about)
        given = {"taskId": "4", "status": "in_progress", **more.pop("given", {})}
        event = {"tool_name": "TaskUpdate", "tool_input": given, **more}
        return str(answer("priorities.py", event).get("permissionDecisionReason", ""))

    return run


@pytest.fixture(name="waiting")
def fixture_waiting(
    red: Callable[..., None], on_github: Callable[..., None]
) -> Callable[[str], None]:
    def leave(kinds: str) -> None:
        on_github(
            *([7, 9] if "hooks" in kinds else []), started=[5] if "started" in kinds else [],
            gaps=[20, 21] if "gaps" in kinds else [], bare=[30, 31] if "bare" in kinds else [],
        )
        if "outside" in kinds:
            red("test-rules", workflow="claude_hooks.yml")
        elif "inside" in kinds:
            red("lint-src")

    return leave


LEVELS = {
    "outside, hooks, started": (f"{OUTSIDE}test-rules.", "Mend test-rules"),
    "hooks, inside, started": (HOOKS, "Mend #9"),
    "inside, started, gaps": (f"{FAILS}lint-src.", "Mend lint-src"),
    "started, gaps, bare": (STARTED, "Mend #5"),
    "gaps, bare": (BARE, "Mend #30"),
}


@pytest.mark.parametrize("kinds", LEVELS)
@pytest.mark.parametrize("other", [*(served for _, served in LEVELS.values()), "Cover #21"])
def test_a_task_starts_only_when_it_is_for_what_comes_first(
    start: Callable[..., str], waiting: Callable[[str], None], kinds: str, other: str
) -> None:
    waiting(kinds)
    expected, served = LEVELS[kinds]
    said = start(other)
    assert (said.startswith(expected), bool(said)) == (other != served, other != served)


@pytest.mark.parametrize(("kinds", "about", "held"), [
    ("inside", "It mends lint-src.", False),
    ("hooks", "It comes after #9.", True),
    ("started", "It comes after #5.", True),
    ("bare", "It comes after #30.", True),
])
def test_a_description_names_a_failure_the_task_is_for_and_no_issue(
    start: Callable[..., str], waiting: Callable[[str], None], kinds: str, about: str, held: bool
) -> None:
    waiting(kinds)
    assert bool(start("Look around", about)) is held


@pytest.mark.parametrize("kinds", ["", "gaps"])
def test_any_task_starts_once_nothing_comes_first(
    start: Callable[..., str], waiting: Callable[[str], None], kinds: str
) -> None:
    waiting(kinds)
    assert start("Look around") == ""


@pytest.mark.parametrize("given", [
    {"status": "pending"},
    {"status": "completed"},
    {"status": None, "subject": "Mend #70"},
])
def test_only_the_start_of_a_task_is_checked(
    start: Callable[..., str], waiting: Callable[[str], None], given: dict[str, str | None]
) -> None:
    waiting("hooks")
    assert start("Look around", given=given) == ""


def test_a_task_is_judged_by_the_title_it_gets_as_it_starts(
    start: Callable[..., str], waiting: Callable[[str], None]
) -> None:
    waiting("hooks")
    given = [{"subject": "Task #4 · Mend #9"}, {"subject": "Look around"}]
    assert [bool(start("Mend #7", given=each)) for each in given] == [False, True]


def test_a_task_that_is_not_there_and_an_agents_own_are_not_held(
    start: Callable[..., str], waiting: Callable[[str], None]
) -> None:
    waiting("hooks")
    told = [start("Look around", given={"taskId": "9"}), start("Look around", agent_id="a1")]
    assert told == ["", ""]


@pytest.mark.parametrize("subject", ["Look around", "Mend #9"])
def test_a_task_in_progress_is_checked_again_when_it_gets_another_title(
    answer: Callable[..., dict[str, Any]], listed: Callable[..., None],
    waiting: Callable[[str], None], subject: str,
) -> None:
    waiting("hooks")
    listed(4, "Mend #7")
    event = {"tool_name": "TaskUpdate", "tool_input": {"taskId": "4", "subject": subject}}
    assert bool(answer("priorities.py", event)) is (subject == "Look around")


@pytest.mark.parametrize("given", [{"addBlocks": ["5"]}, {"status": "pending", "subject": "Wait"}])
def test_a_task_in_progress_is_not_checked_when_its_work_stays_or_stops(
    answer: Callable[..., dict[str, Any]], listed: Callable[..., None],
    waiting: Callable[[str], None], given: dict[str, Any],
) -> None:
    waiting("hooks")
    listed(4, "Look around")
    event = {"tool_name": "TaskUpdate", "tool_input": {"taskId": "4", **given}}
    assert answer("priorities.py", event) == {}


@pytest.mark.parametrize(("kinds", "held"), [
    ("hooks", [True, True]), ("inside", [True, True]), ("started", [False, True]),
    ("bare", [False, True]),
])
def test_the_task_of_the_issue_autopilot_was_started_for_starts_before_other_issues(
    start: Callable[..., str], waiting: Callable[[str], None], tmp_path: Path, kinds: str,
    held: list[bool],
) -> None:
    waiting(kinds)
    (tmp_path / "scratch").mkdir()
    state = {"form": "byissue", "group": [90, 91]}
    (tmp_path / "scratch/autopilot.json").write_text(json.dumps(state))
    scratch = {"scratchpad_dir": str(tmp_path / "scratch")}
    assert [bool(start(f"Mend #{number}", **scratch)) for number in (90, 91)] == held


@pytest.mark.parametrize("kinds", ["hooks", "bare"])
def test_a_change_of_deltahdl_not_pushed_yet_starts_before_an_issue_not_started(
    start: Callable[..., str], waiting: Callable[[str], None], repository: Path, kinds: str
) -> None:
    waiting(kinds)
    (repository / MAIN).write_text("int main() { return 1; }\n")
    assert start("Look around") == ""


def test_a_failure_whose_fix_is_pushed_holds_back_no_start(
    start: Callable[..., str], waiting: Callable[[str], None], commit: Callable[..., None]
) -> None:
    waiting("inside")
    commit(MAIN, "Mend lint-src", push=True)
    assert start("Look around") == ""


def test_no_task_starts_while_github_does_not_say_what_comes_first(
    start: Callable[..., str], waiting: Callable[[str], None],
    program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch,
) -> None:
    waiting("")
    program("gh", "sys.exit('no network')")
    monkeypatch.setattr(time, "sleep", lambda seconds: None)
    assert start("Mend #7").startswith("GitHub did not say")


@pytest.fixture()
def three_tasks(listed: Callable[..., None]) -> None:
    listed(3, "Task #3 · Mend #70", about="It rests on issue 72.")
    listed(40, "Task #40 · Mend #71", "pending", (3,))
    listed(41, "Task #41 · Mend #72", "pending", (40,))


@pytest.mark.usefixtures("three_tasks")
@pytest.mark.parametrize(("tool", "given", "named"), [
    ("Bash", {"command": "cat /tmp/task40/a.sv"}, "task 40"),
    ("Bash", {"command": "ls /tmp", "description": "Look at task #40"}, "task 40"),
    ("Bash", {"command": "gh issue view 71"}, "#71"),
    ("Bash", {"command": "gh issue view --json body 71"}, "#71"),
    ("Write", {"file_path": "/tmp/a.txt", "content": "For issue 71"}, "#71"),
    ("Edit", {"file_path": "/tmp/a.txt", "old_string": "a", "new_string": "Mend #71"}, "#71"),
    ("NotebookEdit", {"notebook_path": "/tmp/a.ipynb", "new_source": "Task 40"}, "task 40"),
    ("Agent", {"prompt": "Read github.com/o/r/issues/71", "description": "Read it"}, "#71"),
])
def test_a_call_that_names_another_task_is_refused(
    ask: Callable[..., str], tool: str, given: dict[str, str], named: str
) -> None:
    assert ask(tool, "", tool_input=given).startswith(
        f"This names {named}, which is for task #40 (Mend #71), and task #3 (Mend #70) is the one"
        " in progress."
    )


@pytest.mark.usefixtures("three_tasks")
def test_a_refusal_says_that_a_finding_goes_into_the_other_issue_now(
    ask: Callable[..., str]
) -> None:
    told = ask("Bash", "gh issue view 71 > /tmp/a.md")
    assert "put it in there now, in one command that ends in gh issue edit" in told


@pytest.mark.usefixtures("three_tasks")
@pytest.mark.parametrize(("tool", "given"), [
    ("Bash", "cat /tmp/task3/a.sv"),
    ("Bash", "gh issue view 70"),
    ("Bash", "gh issue view 72"),
    ("Bash", "gh issue view 73"),
    ("Bash", "head -n 71 /tmp/a.txt"),
    ("Bash", "python3 /tmp/offtask40.py"),
    ("Read", "/tmp/task40/a.sv"),
    ("Bash", "echo 'Next: task 40, #71' >> /tmp/push_state.md"),
    ("Write", "/tmp/task40/push_state.md"),
    ("Bash", "gh issue create --title 'It goes on after #71'"),
    ("Bash", "gh issue edit 71 --body-file /tmp/a.md"),
    ("Bash", f"{COMMIT} -m 'It leaves #71 as it is'"),
    ("Bash", "git push origin main && echo 'task 40 is next'"),
])
def test_a_call_that_names_no_other_task_or_has_rules_of_its_own_passes(
    ask: Callable[..., str], tool: str, given: str
) -> None:
    assert ask(tool, given) == ""


@pytest.mark.usefixtures("three_tasks")
def test_a_turn_the_user_starts_may_be_about_another_task(
    ask: Callable[..., str], run_hook: Callable[..., str]
) -> None:
    refused = []
    for prompt in ("What is #71 about?", rules.CONTINUE_START):
        run_hook("ci_wait.py", {"prompt": prompt}, "hook-prompt")
        refused.append(bool(ask("Bash", "gh issue view 71")))
    assert refused == [False, True]


@pytest.mark.parametrize("status", ["pending", "completed"])
def test_no_call_is_about_another_task_while_none_is_in_progress(
    ask: Callable[..., str], listed: Callable[..., None], status: str
) -> None:
    listed(3, "Mend #70", status)
    listed(40, "Mend #71", "pending", (3,))
    assert ask("Bash", "gh issue view 71") == ""
