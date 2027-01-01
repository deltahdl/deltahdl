import json
import re
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

PUSH = "git push origin main"
SHOWN = "- [ ] it returns — Main.Returns\n"
HALF = "One push finishes the whole task in progress, #1 (Mend #70), and this one does not:"
UNTESTED = "name no test that is in the pushed tree"
UNREAD = "have no outcome that two readings of the standard agree on: one.sv."
FOUND = "filed along the way, and no task's title names them: #72."


def tracked(
    *labels: str, state: str = "OPEN", body: str = SHOWN, by: tuple[dict[str, Any], ...] = ()
) -> dict[str, Any]:
    return {
        "number": 71,
        "state": state,
        "body": body,
        "labels": {"nodes": [{"name": label} for label in labels]},
        "blockedBy": {"nodes": list(by), "pageInfo": {"hasNextPage": False}},
    }


@pytest.fixture(name="github")
def fixture_github(program: Callable[[str, str], Path]) -> Callable[[dict[str, Any] | None], None]:
    def leave(issue: dict[str, Any] | None) -> None:
        program("gh", f"print({json.dumps(json.dumps({'data': {'repository': {'i70': issue}}}))})")

    return leave


@pytest.fixture(name="issues")
def fixture_issues(program: Callable[[str, str], Path]) -> Callable[..., None]:
    def leave(**told: dict[str, Any] | None) -> None:
        program("gh", f"print({json.dumps(json.dumps({'data': {'repository': told}}))})")

    return leave


@pytest.fixture(name="mend")
def fixture_mend(repository: Path, git: Callable[..., str]) -> Callable[..., None]:
    def commit(message: str, name: str = "src/main.cpp", excused: str = "src") -> None:
        with (repository / name).open("a") as changed:
            changed.write("int more;\n")
        said = f"{message}\n\nNo design: {excused}: it is made up"
        git(repository, "commit", "--quiet", "--message", said, "--", name)

    return commit


@pytest.fixture(name="send")
def fixture_send(answer: Callable[..., dict[str, Any]], scratch: Path) -> Callable[..., str]:
    def push(command: str = PUSH, **more: str) -> str:
        event = {"scratchpad_dir": str(scratch), "tool_input": {"command": command}, **more}
        return str(answer("whole_task.py", event).get("permissionDecisionReason", ""))

    return push


@pytest.fixture()
def begun(listed: Callable[..., None], github: Callable[..., None]) -> None:
    listed(1, "Mend #70")
    github(tracked())


@pytest.mark.usefixtures("begun")
def test_a_push_that_finishes_its_task_goes_out(
    mend: Callable[..., None], send: Callable[..., str]
) -> None:
    mend("Mend it\n\nRefs #70")
    assert send() == ""


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("blockers", "expected"),
    [((), False), ((tracked(),), True), ((tracked(state="CLOSED"),), False)],
)
def test_an_issue_linked_as_blocking_is_solved_first(
    mend: Callable[..., None], send: Callable[..., str], github: Callable[..., None],
    blockers: tuple[dict[str, Any], ...], expected: bool,
) -> None:
    github(tracked(by=blockers))
    mend("Mend it\n\nRefs #70")
    assert ("in a task in front of this one: #71." in send()) is expected


@pytest.mark.usefixtures("begun")
def test_the_fix_of_a_blocking_issue_does_not_go_out_with_the_issue_it_blocks(
    mend: Callable[..., None], send: Callable[..., str], github: Callable[..., None]
) -> None:
    github(tracked(by=(tracked(),)))
    mend("Mend it\n\nRefs #70")
    mend("Mend what blocks it\n\nRefs #71", "src/spare.cpp")
    assert "and none that is open in the task" in send()


def test_one_task_solves_an_issue_and_the_one_that_blocks_it(
    listed: Callable[..., None], issues: Callable[..., None], mend: Callable[..., None],
    send: Callable[..., str],
) -> None:
    listed(1, "Mend #70 and #71")
    issues(i70=tracked(by=(tracked(),)), i71=tracked())
    mend("Mend it\n\nRefs #70")
    mend("Mend what blocks it\n\nRefs #71", "src/spare.cpp")
    assert send() == ""


@pytest.fixture(name="share")
def fixture_share(
    listed: Callable[..., None], issues: Callable[..., None]
) -> Callable[[dict[str, Any]], None]:
    def leave(second: dict[str, Any]) -> None:
        listed(1, "Mend #70 and #72")
        issues(i70=tracked(), i72=second)

    return leave


@pytest.mark.parametrize(("second", "expected"), [("#72", False), ("#70", True)])
def test_a_push_holds_a_commit_for_every_issue_of_its_task(
    share: Callable[..., None], mend: Callable[..., None], send: Callable[..., str], second: str,
    expected: bool,
) -> None:
    share(tracked())
    mend("Mend it\n\nRefs #70")
    mend(f"Mend more\n\nRefs {second}", "src/spare.cpp")
    assert ("These open issues of the task have no commit" in send()) is expected


@pytest.mark.parametrize("case", [("Refs #72", ""), ("About #72", " any that has it: #72.")])
@pytest.mark.parametrize("label", ["hooks", "memories"])
def test_an_issue_about_the_hooks_or_the_memories_needs_a_commit_and_no_test(
    share: Callable[..., None], mend: Callable[..., None], send: Callable[..., str], label: str,
    case: tuple[str, str],
) -> None:
    share(tracked(label, body="- [ ] the hook says so\n"))
    line, expected = case
    mend(f"Mend a hook\n\n{line}", "README.md")
    mend("Mend it\n\nRefs #70")
    said = send()
    assert (expected in said, UNTESTED in said, bool(said)) == (True, False, bool(expected))


@pytest.fixture(name="found")
def fixture_found(
    listed: Callable[..., None], issues: Callable[..., None], scratch: Path,
    mend: Callable[..., None],
) -> Callable[[dict[str, Any] | None], None]:
    def leave(finding: dict[str, Any] | None) -> None:
        listed(1, "Mend #70")
        issues(i70=tracked(), i72=finding)
        (scratch / "findings.txt").write_text("72\n")
        mend("Mend it\n\nRefs #70")

    return leave


@pytest.mark.parametrize(
    ("finding", "expected"),
    [
        (tracked(), True),
        (tracked("hooks"), True),
        (tracked(state="CLOSED"), False),
        (tracked("needs decision"), False),
        (None, False),
    ],
)
def test_a_problem_found_along_the_way_is_solved_in_the_push(
    found: Callable[..., None], send: Callable[..., str], finding: dict[str, Any] | None,
    expected: bool,
) -> None:
    found(finding)
    assert (FOUND in send()) is expected


@pytest.mark.parametrize(
    ("said", "expected"), [(("Mend #72", ""), False), (("Look around", "See #72"), True)]
)
def test_an_issue_that_has_a_task_of_its_own_is_no_finding(
    found: Callable[..., None], send: Callable[..., str], listed: Callable[..., None],
    said: tuple[str, str], expected: bool,
) -> None:
    found(tracked())
    subject, about = said
    listed(2, subject, "pending", (1,), about)
    assert (FOUND in send()) is expected


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("body", "expected"),
    [
        ("Prose alone.\n", False),
        ("- [x] shown by a run\n", False),
        ("- [ ] it stops\n", True),
        ("- [ ] it stops — Main.Stops\n", True),
        ("- [ ] it stops — Main.DISABLED_Returns\n", True),
        (f"{SHOWN}- [ ] it stops\n", True),
    ],
)
def test_each_case_left_names_a_test_of_the_pushed_tree(
    mend: Callable[..., None], send: Callable[..., str], github: Callable[..., None], body: str,
    expected: bool,
) -> None:
    github(tracked(body=body))
    mend("Mend it\n\nRefs #70")
    assert (UNTESTED in send()) is expected


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("name", "expected"), [("one.sv", True), ("one.txt", False)]
)
def test_a_design_tried_by_hand_holds_the_push(
    mend: Callable[..., None], send: Callable[..., str], scratch: Path, name: str, expected: bool
) -> None:
    (scratch / name).write_text("module top; endmodule\n")
    mend("Mend it\n\nRefs #70")
    assert (UNREAD in send()) is expected


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("A=1 git push", True),
        ("{ git push; }", True),
        ("echo $(git push origin main)", True),
        ("git --no-pager push origin main", True),
        ("bash -c 'git push'", True),
        ("grep 'a\\|git push' README.md", False),
    ],
)
def test_a_push_is_held_wherever_it_stands_in_a_command(
    mend: Callable[..., None], send: Callable[..., str], command: str, expected: bool
) -> None:
    mend("Mend it")
    assert (HALF in send(command)) is expected


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("name", "expected"),
    [
        ("src/new.cpp", True),
        ("src/na\u00efve.cpp", True),
        ('src/a"b.cpp', True),
        ("notes.txt", False),
    ],
)
def test_no_change_of_the_task_stays_uncommitted(
    mend: Callable[..., None],
    send: Callable[..., str],
    repository: Path,
    name: str,
    expected: bool,
) -> None:
    mend("Mend it\n\nRefs #70")
    (repository / name).write_text("int fresh;\n")
    assert (f"These changes of deltahdl are not committed: {name}." in send()) is expected


@pytest.mark.usefixtures("begun")
def test_no_commit_of_the_task_stands_after_the_pushed_one(
    mend: Callable[..., None], send: Callable[..., str]
) -> None:
    mend("Mend it\n\nRefs #70")
    mend("Mend the rest\n\nRefs #70", "src/spare.cpp")
    assert "These commits of the task stand after the one it sends" in send(
        "git push origin HEAD~1:main"
    )


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(("lines", "expected"), [("Refs #80", True), ("No clause: a name", False)])
def test_a_commit_for_another_task_waits_for_its_own_push(
    mend: Callable[..., None], send: Callable[..., str], lines: str, expected: bool
) -> None:
    mend("Mend it\n\nRefs #70")
    mend(f"Mend another\n\n{lines}", "src/spare.cpp")
    assert ("and none that is open in the task" in send()) is expected


@pytest.mark.usefixtures("begun")
def test_the_refusal_names_the_task(mend: Callable[..., None], send: Callable[..., str]) -> None:
    mend("Mend another\n\nRefs #80")
    assert send().splitlines()[0] == HALF


@pytest.mark.parametrize(
    "issue",
    [
        None,
        tracked(state="CLOSED"),
        tracked("needs decision"),
        tracked(by=(tracked("needs decision"),)),
    ],
)
def test_an_issue_that_nothing_is_left_to_do_for_is_not_asked_for(
    listed: Callable[..., None], github: Callable[..., None], mend: Callable[..., None],
    send: Callable[..., str], issue: dict[str, Any] | None,
) -> None:
    listed(1, "Mend #70")
    github(issue)
    mend("Mend a name\n\nNo clause: a name")
    assert send() == ""


def test_a_task_that_names_no_issue_sends_no_commit_of_another(
    listed: Callable[..., None], mend: Callable[..., None], send: Callable[..., str]
) -> None:
    listed(1, "Look around")
    mend("Mend it\n\nRefs #70")
    assert "and none that is open in the task" in send()


def test_a_push_without_a_task_in_progress_waits(
    listed: Callable[..., None], mend: Callable[..., None], send: Callable[..., str]
) -> None:
    listed(1, "Mend #70", "pending")
    mend("Mend it\n\nRefs #70")
    assert send().startswith("Work goes on under the first task of the list alone")


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize("job", ["lint", "assert-coverage-unit-tests"])
def test_the_fix_of_a_failing_run_goes_out_alone(
    mend: Callable[..., None], send: Callable[..., str], repository: Path,
    runs: Callable[..., None], job: str,
) -> None:
    runs(("deltahdl.yml", "FAILURE", (job,)))
    mend(f"Mend {job}")
    (repository / "src/spare.cpp").write_text("int half;\n")
    assert (send() == "") is (job == "lint")


@pytest.mark.usefixtures("begun")
@pytest.mark.parametrize(
    ("run", "first"),
    [
        (("SUCCESS", ()), HALF),
        (("FAILURE", ("lint",)), "This push mends a failing run, and is held"),
    ],
)
def test_a_change_without_a_test_waits_whatever_it_mends(
    mend: Callable[..., None], send: Callable[..., str], runs: Callable[..., None],
    run: tuple[str, tuple[str, ...]], first: str,
) -> None:
    runs(("deltahdl.yml", *run))
    mend("Mend lint\n\nRefs #70", excused="lib")
    assert re.match(rf"{re.escape(first)}.*adds or changes no test: ", send(), re.DOTALL)


@pytest.mark.usefixtures("begun")
def test_a_push_waits_while_github_does_not_say_what_failed(
    mend: Callable[..., None], send: Callable[..., str], runs: Callable[..., None]
) -> None:
    runs(down=True)
    mend("Mend it\n\nRefs #70")
    assert send().startswith("GitHub did not say")


@pytest.mark.usefixtures("begun")
def test_a_push_waits_while_github_does_not_answer(
    mend: Callable[..., None], send: Callable[..., str], program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(time, "sleep", lambda _: None)
    program("gh", "sys.exit('no network')")
    mend("Mend it\n\nRefs #70")
    assert send().startswith("GitHub did not say")


@pytest.mark.parametrize(("command", "more"), [("git status", {}), (PUSH, {"agent_id": "a1"})])
def test_only_a_push_of_the_session_itself_is_judged(
    mend: Callable[..., None], send: Callable[..., str], command: str, more: dict[str, str]
) -> None:
    mend("Mend it\n\nRefs #70")
    assert send(command, **more) == ""


def test_a_push_without_a_change_of_deltahdl_needs_no_finished_task(
    mend: Callable[..., None], send: Callable[..., str]
) -> None:
    mend("Tell more", "README.md")
    assert send() == ""
