import json
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

SESSION = "a-session"
MAIN = "src/main.cpp"
SPARE = "src/spare.cpp"
WORK = "python3 .claude/scripts/lrm.py work"
OUTSIDE = "Work outside src/, lib/cpp/ and test/src/ comes first, and this is open: "
FAILS = "What fails in deltahdl.yml comes before tasks and autopilot, and this fails: "
TASKS = "The tasks in the task list come before autopilot, and these are open: "
STARTED = "What is started is finished before anything new"
PUSH = "All of that is committed, so push it now"
UNIT = "assert-coverage-unit-tests: line 3"


@pytest.fixture(name="ask")
def fixture_ask(
    answer: Callable[..., dict[str, Any]],
    repository: Path,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> Callable[..., str]:
    monkeypatch.setenv("HOME", str(tmp_path / "home"))

    def run(tool: str, given: str, **more: Any) -> str:
        key = {"Bash": "command", "Agent": "prompt", "NotebookEdit": "notebook_path"}
        event = {
            "session_id": SESSION,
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
def fixture_red(repository: Path, git: Callable[..., str]) -> Callable[..., None]:
    def leave(
        *names: str, workflow: str = "deltahdl", said: str = "it failed", shown: str = "origin/main"
    ) -> None:
        sha, charged = git(repository, "rev-parse", "origin/main", shown).split()
        held = [{"name": name, "said": said, "charged": charged} for name in names]
        failures = [{**failure, "workflow": workflow} for failure in held]
        record = {"sha": sha, "failures": [] if said == UNIT else failures, "stops": held}
        (repository / ".git/judge_run.json").write_text(json.dumps(record))

    return leave


@pytest.fixture(name="task")
def fixture_task(tmp_path: Path) -> Callable[..., None]:
    def leave(number: int, subject: str, status: str = "pending") -> None:
        folder = tmp_path / "home/.claude/tasks" / SESSION
        folder.mkdir(parents=True, exist_ok=True)
        held = {"id": str(number), "subject": subject, "status": status}
        (folder / f"{number}.json").write_text(json.dumps(held))

    return leave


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
    ask: Callable[..., str], owing: Callable[[str], str], repository: Path, git: Callable[..., str]
) -> Callable[[str], str]:
    def run(lines: str) -> str:
        owing("OPEN")
        (repository / MAIN).write_text("int main() { return 1; }\n")
        git(repository, "add", MAIN)
        return ask("Bash", f"git commit -m 'Mend it\n\n{lines}'")

    return run


@pytest.fixture(name="leave_open")
def fixture_leave_open(
    red: Callable[..., None], task: Callable[..., None], repository: Path
) -> Callable[[str], None]:
    def leave(kinds: str) -> None:
        red(*(["Suite.Case"] if "failure" in kinds else []))
        task(3, "Mend #70 and #71", "pending" if "task" in kinds else "completed")
        if "file" in kinds:
            (repository / "README.md").write_text("Changed.\n")

    return leave


@pytest.mark.parametrize(
    ("kinds", "expected"),
    [
        ("file, failure, task", f"{OUTSIDE}README.md."),
        ("failure, task", f"{FAILS}Suite.Case."),
        ("task", f"{TASKS}task 3 #70 #71."),
        ("", ""),
    ],
)
def test_the_first_level_with_open_work_holds_back_the_rest(
    ask: Callable[..., str], leave_open: Callable[[str], None], kinds: str, expected: str
) -> None:
    leave_open(kinds)
    said = ask("Bash", f"{WORK} 6.18")
    assert (said.startswith(expected), bool(said)) == (True, bool(expected))


@pytest.mark.parametrize("name", ["Suite.Case", "Suite.Other"])
def test_work_on_deltahdl_names_the_failure_it_is_for(
    ask: Callable[..., str], red: Callable[..., None], repository: Path,
    git: Callable[..., str], name: str,
) -> None:
    red("Suite.Case")
    (repository / MAIN).write_text("int main() { return 1; }\n")
    git(repository, "add", MAIN)
    asked = [
        ("Bash", f"{WORK} --for {name} 6.18"),
        ("Edit", f"{{root}}/{MAIN}"),
        ("NotebookEdit", f"{{root}}/{MAIN}"),
        ("Bash", f"git commit -m 'Mend {name}'"),
        ("Agent", f"For {name}, find every caller in {{root}}/src"),
    ]
    told = ["names none of them, so it waits" in ask(*each) for each in asked]
    assert told == [name == "Suite.Other"] * len(asked)


@pytest.mark.parametrize("name", ["70", "'task 3'", "72"])
def test_work_on_deltahdl_names_an_open_task_or_its_issue(
    ask: Callable[..., str], task: Callable[..., None], name: str
) -> None:
    task(3, "Mend #70")
    task(4, "Mend #72", "completed")
    assert bool(ask("Bash", f"{WORK} --for {name} 6.18")) is (name == "72")


@pytest.mark.parametrize(
    ("asked", "expected"),
    [
        (("5", "OPEN"), ""),
        (("70", "OPEN"), STARTED),
        (("5", "CLOSED"), TASKS),
        (("70", "CLOSED"), ""),
    ],
)
def test_started_work_is_finished_before_a_task_is_begun(
    ask: Callable[..., str], task: Callable[..., None], owing: Callable[[str], str],
    asked: tuple[str, str], expected: str,
) -> None:
    name, state = asked
    owing(state)
    task(3, "Mend #70")
    said = ask("Bash", f"{WORK} --for {name} 6.18")
    assert (said.startswith(expected), bool(said)) == (True, bool(expected))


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


def test_the_issue_autopilot_was_started_for_is_worked_at_once(
    ask: Callable[..., str], owing: Callable[[str], str], tmp_path: Path
) -> None:
    owing("OPEN")
    (tmp_path / "scratch").mkdir()
    state = {"form": "byissue", "group": [90, 91]}
    (tmp_path / "scratch/autopilot.json").write_text(json.dumps(state))
    told = [bool(ask("Bash", f"{WORK} --for {name} 6.18")) for name in ("90", "91")]
    assert told == [False, True]


def test_a_fix_that_waits_for_its_run_finishes_nothing(
    ask: Callable[..., str], task: Callable[..., None], owing: Callable[[str], str],
    commit: Callable[..., None],
) -> None:
    owing("OPEN")
    commit(MAIN, "Mend the rest of it\n\nRefs #5", push=True)
    task(3, "Mend #70")
    told = [ask("Bash", f"{WORK} --for {name} 6.18") for name in ("5", "70")]
    assert [said.partition(",")[0] for said in told] == ["", STARTED]


def test_work_waits_when_github_does_not_say_what_is_finished(
    ask: Callable[..., str], owing: Callable[[str], str], program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    owing("OPEN")
    program("gh", "sys.exit('no network')")
    monkeypatch.setattr(time, "sleep", lambda seconds: None)
    told = [ask("Bash", f"{WORK} --for 5 6.18"), ask("Read", f"{{root}}/{MAIN}")]
    assert (told[0].startswith("GitHub did not say"), told[1]) == (True, "")


def test_no_work_on_deltahdl_is_done_beside_work_outside_it(
    ask: Callable[..., str], red: Callable[..., None], repository: Path
) -> None:
    red("Suite.Case")
    (repository / "README.md").write_text("Changed.\n")
    assert ask("Bash", f"{WORK} --for Suite.Case 6.18").endswith(
        "This declaration is work on deltahdl, so it waits until that is finished, committed and"
        " pushed."
    )


@pytest.mark.parametrize(
    ("workflow", "said", "expected"),
    [
        ("deltahdl", "assert-coverage-integration-tests: line 3", f"{FAILS}Area."),
        ("claude_hooks", "it failed", f"{OUTSIDE}Area."),
        ("deltahdl", UNIT, ""),
    ],
)
def test_each_failure_belongs_to_a_level(
    ask: Callable[..., str], red: Callable[..., None], workflow: str, said: str, expected: str
) -> None:
    red("Area", workflow=workflow, said=said)
    told = ask("Bash", f"{WORK} 6.18")
    assert (told.startswith(expected), bool(told)) == (True, bool(expected))


def test_a_failure_whose_fix_is_pushed_holds_nothing_back(
    ask: Callable[..., str], red: Callable[..., None], commit: Callable[..., None]
) -> None:
    red("Suite.Case", "Suite.Other")
    commit(MAIN, "Mend Suite.Case and Suite.Other", push=True)
    assert ask("Bash", f"{WORK} 6.18") == ""


@pytest.mark.parametrize(
    ("message", "expected"), [("Mend Suite.Case", ""), ("Change it", f"{FAILS}Suite.Case.")]
)
def test_a_fix_the_push_judged_last_already_had_holds_nothing_back(
    ask: Callable[..., str], red: Callable[..., None], commit: Callable[..., None],
    message: str, expected: str,
) -> None:
    commit(MAIN, message, push=True)
    red("Suite.Case", shown="origin/main~1")
    said = ask("Bash", f"{WORK} 6.18")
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
    red("Suite.Case")
    commit(MAIN, "Mend Suite.Case")
    said = ask(*asked)
    assert (PUSH in said and not said.startswith("told: ")) is refused


@pytest.mark.usefixtures("ci_runs")
def test_a_written_fix_is_pushed_while_a_run_is_watched_as_well(
    ask: Callable[..., str], red: Callable[..., None], commit: Callable[..., None]
) -> None:
    red("Suite.Case")
    commit(MAIN, "Mend Suite.Case")
    assert PUSH in ask("Read", f"{{root}}/{SPARE}")


@pytest.mark.usefixtures("ci_runs")
@pytest.mark.parametrize(
    ("workflow", "expected"),
    [("deltahdl", f"{FAILS}lint."), ("claude_hooks", f"{OUTSIDE}lint.")],
)
def test_a_job_that_failed_counts_before_the_verdict(
    ask: Callable[..., str], repository: Path, git: Callable[..., str], workflow: str, expected: str
) -> None:
    note = repository / f".git/watched/{workflow}.yml.red"
    note.parent.mkdir()
    sha = git(repository, "rev-parse", "HEAD").strip()
    note.write_text(json.dumps({"sha": sha, "names": ["lint", "lint"]}))
    assert ask("Bash", f"{WORK} 6.18").startswith(expected)


@pytest.mark.usefixtures("ci_runs")
def test_a_commit_outside_deltahdl_goes_out_first_while_a_run_is_watched_too(
    ask: Callable[..., str], commit: Callable[..., None]
) -> None:
    commit(".github/workflows/notes.yml", "Check every push")
    assert PUSH in ask("Read", f"{{root}}/{MAIN}")


def test_a_commit_of_deltahdl_is_no_work_outside_it(
    ask: Callable[..., str], commit: Callable[..., None]
) -> None:
    commit(MAIN, "Change it")
    assert ask("Bash", f"{WORK} 6.18") == ""


def test_a_read_is_told_what_comes_first(ask: Callable[..., str], red: Callable[..., None]) -> None:
    red("Suite.Case")
    assert ask("Read", f"{{root}}/{MAIN}") == (
        f"told: {FAILS}Suite.Case. Read deltahdl now for that alone."
    )


@pytest.mark.parametrize(
    ("tool", "given"),
    [
        ("Bash", "ls"),
        ("Bash", "git commit --allow-empty -m 'Change nothing'"),
        ("Read", "/etc/hosts"),
        ("Edit", "{root}/README.md"),
        ("Agent", "Read the documentation of hooks"),
    ],
)
def test_what_is_no_work_on_deltahdl_is_never_held(
    ask: Callable[..., str], red: Callable[..., None], tool: str, given: str
) -> None:
    red("Suite.Case")
    assert ask(tool, given) == ""


def test_an_agent_is_held_by_its_own_rules_alone(
    ask: Callable[..., str], red: Callable[..., None]
) -> None:
    red("Suite.Case")
    assert ask("Bash", f"cat {MAIN}", agent_id="a1") == ""


def test_a_purpose_is_kept_nowhere_without_a_scratchpad(
    ask: Callable[..., str], task: Callable[..., None]
) -> None:
    task(3, "Mend #70")
    asked = [("Bash", f"{WORK} --for 70 6.18"), ("Edit", f"{{root}}/{MAIN}")]
    assert [bool(ask(*each, scratchpad_dir="")) for each in asked] == [False, True]
