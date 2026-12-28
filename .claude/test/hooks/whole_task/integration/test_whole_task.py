import json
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


def tracked(
    *labels: str, state: str = "OPEN", body: str = SHOWN, by: tuple[dict[str, Any], ...] = ()
) -> dict[str, Any]:
    return {
        "number": 71,
        "state": state,
        "body": body,
        "labels": {"nodes": [{"name": label} for label in labels]},
        "blockedBy": {"nodes": list(by)},
    }


@pytest.fixture(name="github")
def fixture_github(program: Callable[[str, str], Path]) -> Callable[[dict[str, Any] | None], None]:
    def leave(issue: dict[str, Any] | None) -> None:
        program("gh", f"print({json.dumps(json.dumps({'data': {'repository': {'i70': issue}}}))})")

    return leave


@pytest.fixture(name="mend")
def fixture_mend(repository: Path, git: Callable[..., str]) -> Callable[..., None]:
    def commit(message: str, name: str = "src/main.cpp") -> None:
        with (repository / name).open("a") as changed:
            changed.write("int more;\n")
        git(repository, "commit", "--quiet", "--message", message, "--", name)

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
    assert ("(put the work done here aside meanwhile): #71." in send()) is expected


@pytest.mark.usefixtures("begun")
def test_the_fix_of_a_blocking_issue_does_not_go_out_with_the_issue_it_blocks(
    mend: Callable[..., None], send: Callable[..., str], github: Callable[..., None]
) -> None:
    github(tracked(by=(tracked(),)))
    mend("Mend it\n\nRefs #70")
    mend("Mend what blocks it\n\nRefs #71", "src/spare.cpp")
    assert "and none that is open in the task" in send()


def test_a_blocking_issue_of_the_same_batch_goes_out_with_it(
    mend: Callable[..., None], send: Callable[..., str], listed: Callable[..., None],
    program: Callable[[str, str], Path],
) -> None:
    listed(1, "Cover #70 and #71")
    held = {"i70": tracked(by=(tracked(),)), "i71": tracked()}
    program("gh", f"print({json.dumps(json.dumps({'data': {'repository': held}}))})")
    mend("Cover both\n\nRefs #70\nRefs #71")
    assert send() == ""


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
def test_the_fix_of_a_failing_run_goes_out_alone(
    mend: Callable[..., None], send: Callable[..., str], repository: Path, git: Callable[..., str]
) -> None:
    sha = git(repository, "rev-parse", "HEAD").strip()
    stop = {"name": "Suite.Case", "said": "it failed", "charged": sha}
    (repository / ".git/judge_run.json").write_text(json.dumps({"sha": sha, "stops": [stop]}))
    mend("Mend Suite.Case")
    (repository / "src/spare.cpp").write_text("int half;\n")
    assert send() == ""


@pytest.mark.usefixtures("begun")
def test_a_verdict_that_cannot_be_read_holds_the_push(
    mend: Callable[..., None], send: Callable[..., str], repository: Path
) -> None:
    (repository / ".git/judge_run.json").write_text("{")
    mend("Mend it\n\nRefs #70")
    assert "cannot be read" in send()


@pytest.mark.usefixtures("begun")
def test_a_push_waits_while_github_does_not_answer(
    mend: Callable[..., None], send: Callable[..., str], program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(time, "sleep", lambda _: None)
    program("gh", "sys.exit('no network')")
    mend("Mend it\n\nRefs #70")
    assert send().startswith("GitHub did not say which of the issues")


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


@pytest.fixture(name="noted")
def fixture_noted(
    answer: Callable[..., dict[str, Any]], listed: Callable[..., None],
    program: Callable[[str, str], Path], scratch: Path,
) -> Callable[..., str]:
    def push(subject: str = "Mend #70 and #71") -> str:
        listed(1, subject)
        held = {f"i{number}": {**tracked(), "number": number} for number in (70, 71)}
        program("gh", f"print({json.dumps(json.dumps({'data': {'repository': held}}))})")
        event = {"scratchpad_dir": str(scratch), "tool_input": {"command": PUSH}}
        said = answer("whole_task.py", event)
        told = str(said.get("permissionDecisionReason", said.get("additionalContext", "")))
        return told.partition("no file in common: ")[2].partition(". The push")[0]

    return push


@pytest.mark.parametrize(
    ("first", "other", "expected"),
    [
        ("src/main.cpp", "src/spare.cpp", "#70; #71"),
        ("src/main.cpp", "src/main.cpp", ""),
        ("src/main.cpp", "README.md", ""),
    ],
)
def test_issues_of_a_task_that_share_no_file_are_told_of(
    mend: Callable[..., None], noted: Callable[..., str], first: str, other: str, expected: str
) -> None:
    mend("Mend it\n\nRefs #70", first)
    mend("Mend the other\n\nRefs #71", other)
    assert noted() == expected


def test_a_list_of_files_is_no_code_two_issues_share(
    mend: Callable[..., None], noted: Callable[..., str]
) -> None:
    mend("Mend it\n\nRefs #70", "src/main.cpp")
    mend("Mend the other\n\nRefs #71", "src/spare.cpp")
    mend("List both\n\nRefs #70\nRefs #71", "src/CMakeLists.txt")
    assert noted() == "#70; #71"


def test_a_commit_for_two_issues_is_code_they_share(
    mend: Callable[..., None], noted: Callable[..., str]
) -> None:
    mend("Mend both\n\nRefs #70\nRefs #71")
    assert noted() == ""


def test_a_task_that_closes_issues_is_told_of_the_code_it_changes(
    mend: Callable[..., None], noted: Callable[..., str]
) -> None:
    mend("Mend it\n\nRefs #70", "src/main.cpp")
    mend("Mend the other\n\nRefs #71", "src/spare.cpp")
    assert noted("Close #70 and #71") == "#70; #71"
