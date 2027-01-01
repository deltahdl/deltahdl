import json
import os
import re
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import lrm
import rules

CLAUDE = Path(__file__).resolve().parents[3]
SETTINGS = json.loads((CLAUDE / "settings.json").read_text())["hooks"]
SKILLS = sorted(path.parent.name for path in CLAUDE.glob("skills/*/SKILL.md"))
KEPT_OF_A_SKILL = 20000
MAIN = "src/main.cpp"
INDEX = lrm.index_path("1800-2023").relative_to(Path.home())
SHOWN = (
    "=== IEEE 1800-2023 §6.18 A title (part 1 of 1)\nA line\n[lrm-read 1800-2023 6.18 part 1/1"
    " lines 1]\n"
)
DECLARED = "[lrm-work 1800-2023 6.18]\n"
WORK = "python3 .claude/scripts/lrm.py work --for 'task 1' 6.18"
HOOKED = [(event, entry["matcher"] if "matcher" in entry else "", hook)
          for event, entries in SETTINGS.items() for entry in entries for hook in entry["hooks"]]
COMMANDS = [(event, matcher, hook["command"])
            for event, matcher, hook in HOOKED if not hook.get("asyncRewake")]
SUMMARY = next(hook["command"] for event, _, hook in HOOKED if event == "PostCompact")
@pytest.fixture(name="project")
def fixture_project(
    repository: Path, git: Callable[..., str], on_github: Callable[..., None]
) -> Path:
    on_github()
    shutil.copytree(
        CLAUDE / "hooks", repository / ".claude/hooks", ignore=shutil.ignore_patterns("__pycache__")
    )
    (repository / ".gitignore").write_text("__pycache__/\n")
    git(repository, "add", "--all")
    git(repository, "commit", "--quiet", "--message", "Add the hooks")
    git(repository, "push", "--quiet", "origin", "main")
    return repository


@pytest.fixture(name="start")
def fixture_start(
    project: Path, scratch: Path, tmp_path: Path
) -> Callable[[str, dict[str, Any]], str]:
    index = tmp_path / "home" / INDEX
    index.parent.mkdir(parents=True)
    index.write_text(json.dumps({"6.18": {}}))

    def run(command: str, event: dict[str, Any]) -> str:
        environment = {
            **os.environ,
            "CLAUDE_PROJECT_DIR": str(project),
            "HOME": str(tmp_path / "home"),
        }
        sent = {
            "session_id": "a-session",
            "cwd": str(project),
            "scratchpad_dir": str(scratch),
            "background_tasks": [],
            **event,
        }
        done = subprocess.run(
            ["bash", "-c", command],
            input=json.dumps(sent),
            capture_output=True,
            text=True,
            check=True,
            env=environment,
        )
        return done.stdout

    return run


@pytest.fixture(name="claude_code")
def fixture_claude_code(start: Callable[[str, dict[str, Any]], str]) -> Callable[..., list[str]]:
    def send(name: str, subject: str, **event: Any) -> list[str]:
        answers = [
            start(command, {"hook_event_name": name, **event})
            for hooked, matcher, command in COMMANDS
            if hooked == name and (matcher in ("", "*") or re.fullmatch(matcher, subject))
        ]
        return [answer for answer in answers if answer]

    return send


@pytest.fixture(name="allowed")
def fixture_allowed(claude_code: Callable[..., list[str]]) -> Callable[..., bool]:
    def ask(tool: str, agent_id: str = "", **tool_input: Any) -> bool:
        answers = claude_code(
            "PreToolUse", tool, tool_name=tool, agent_id=agent_id, tool_input=tool_input
        )
        return all(
            json.loads(answer)["hookSpecificOutput"].get("permissionDecision") != "deny"
            for answer in answers
        )

    return ask


@pytest.mark.parametrize(
    ("event", "command"), [(event, command) for event, _, command in COMMANDS]
)
def test_every_hook_starts_and_lets_an_ordinary_event_pass(
    start: Callable[[str, dict[str, Any]], str], event: str, command: str
) -> None:
    assert "deny" not in start(
        command,
        {
            "hook_event_name": event,
            "tool_name": "Bash",
            "tool_input": {"command": "ls"},
            "tool_response": {},
        },
    )


def test_a_source_file_is_changed_and_committed_under_its_clause(
    claude_code: Callable[..., list[str]],
    allowed: Callable[..., bool],
    project: Path,
    git: Callable[..., str],
    listed: Callable[..., None],
) -> None:
    listed(1, "Change it as #70 asks")
    path = str(project / MAIN)
    steps = [allowed("Edit", file_path=path, old_string="0", new_string="1")]
    for output in (SHOWN, DECLARED):
        claude_code(
            "PostToolUse",
            "Bash",
            tool_name="Bash",
            tool_input={"command": "lrm.py"},
            tool_response={"stdout": output},
        )
    steps.append(allowed("Bash", command=WORK))
    steps.append(allowed("Edit", file_path=path, old_string="0", new_string="1"))
    (project / MAIN).write_text("int main() { return 1; }\n")
    git(project, "add", MAIN)
    steps.append(allowed("Bash", command="git commit -m 'Change it\n\nRefs #70'"))
    message = "Change it as §6.18 has it\n\nRefs #70"
    steps.append(allowed("Bash", command=f"git commit -m '{message}'"))
    steps.append(allowed("Edit", file_path=path, old_string="1", new_string="0"))
    assert steps == [False, True, True, False, True, False]


def test_a_clause_that_the_index_of_lrm_py_lacks_is_said_not_to_exist(
    claude_code: Callable[..., list[str]], project: Path, git: Callable[..., str]
) -> None:
    (project / MAIN).write_text("int main() { return 1; }\n")
    git(project, "add", MAIN)
    command = "git commit -m 'Change it as §99.99 has it\n\nRefs #70'"
    told = claude_code("PreToolUse", "Bash", tool_name="Bash", tool_input={"command": command})
    assert "which IEEE 1800-2023 does not have" in "".join(told)


@pytest.mark.parametrize("name", ["README.md", MAIN])
def test_deltahdl_is_read_but_not_changed_while_work_outside_it_is_open(
    allowed: Callable[..., bool], claude_code: Callable[..., list[str]], project: Path,
    listed: Callable[..., None], name: str,
) -> None:
    listed(1, "Look around")
    allowed("Bash", command=WORK)
    for output in (SHOWN, DECLARED):
        claude_code("PostToolUse", "Bash", tool_name="Bash", tool_input={"command": "lrm.py"},
                    tool_response={"stdout": output})
    (project / name).write_text("int main() { return 1; }\n")
    path = str(project / MAIN)
    told = [allowed("Read", file_path=path), allowed("Edit", file_path=path, new_string="2")]
    assert told == [True, name == MAIN]


def test_an_agent_edits_under_its_own_clause_and_leaves_git_to_the_session(
    allowed: Callable[..., bool], claude_code: Callable[..., list[str]], project: Path,
    listed: Callable[..., None],
) -> None:
    listed(1, "Change it as #70 asks")

    def ask() -> list[bool]:
        asked = [
            ("Read", {"file_path": str(project / MAIN)}),
            ("Bash", {"command": f"sed -n 1p {MAIN} > /tmp/kept && git status"}),
            ("Bash", {"command": f"rm {MAIN}"}),
            ("Edit", {"file_path": str(project / MAIN), "old_string": "0", "new_string": "1"}),
            ("Bash", {"command": "git stash"}),
        ]
        return [allowed(tool, agent_id="a1", **given) for tool, given in asked]

    def declare(agent_id: str) -> None:
        allowed("Bash", command=WORK, agent_id=agent_id)
        for output in (SHOWN, DECLARED):
            claude_code("PostToolUse", "Bash", tool_name="Bash", tool_input={"command": "lrm.py"},
                        tool_response={"stdout": output}, agent_id=agent_id)

    declare("")
    before = ask()
    declare("a1")
    assert (before, ask()) == ([True, True, False, False, False], [True, True, True, True, False])


def test_a_broken_hook_refuses_its_calls_until_it_is_repaired(
    allowed: Callable[..., bool], project: Path
) -> None:
    for name in ("guard_bash.py", "guard_edit.py"):
        (project / ".claude/hooks" / name).write_text("a = (")
    asked = [("Bash", {"command": "ls"}), ("Edit", {"file_path": str(project / MAIN)}),
             ("Edit", {"file_path": str(project / ".claude/hooks/guard_bash.py")})]
    assert [allowed(tool, **given) for tool, given in asked] == [False, False, True]


@pytest.mark.usefixtures("deltahdl_runs")
def test_every_call_waits_while_deltahdl_yml_runs_unless_the_user_asks_for_it(
    allowed: Callable[..., bool], claude_code: Callable[..., list[str]]
) -> None:
    def ask() -> list[bool]:
        return [
            allowed("Read", file_path="README.md"),
            allowed("Glob", pattern="*"),
            allowed("Bash", command="ls"),
        ]

    before = ask()
    claude_code("UserPromptSubmit", "", prompt="List the files")
    asked = ask()
    claude_code("Stop", "", transcript_path=os.devnull)
    assert (before, asked, ask()) == ([False] * 3, [True] * 3, [False] * 3)


@pytest.mark.usefixtures("tools_run")
def test_no_call_waits_while_another_workflow_runs(
    allowed: Callable[..., bool], project: Path, git: Callable[..., str],
    listed: Callable[..., None],
) -> None:
    listed(1, "Look around")
    workflow = project / ".github/workflows/notes.yml"
    workflow.parent.mkdir(parents=True, exist_ok=True)
    workflow.write_text("name: notes\non:\n  push:\n")
    git(project, "add", str(workflow))
    git(project, "commit", "--quiet", "--message", "Check every push")
    asked = [
        ("Bash", {"command": "sed -n 1p README.md"}),
        ("Bash", {"command": "git commit --allow-empty -m 'Change it'"}),
        ("Edit", {"file_path": str(project / "README.md"), "old_string": "A", "new_string": "B"}),
        ("TaskUpdate", {"taskId": "3", "status": "completed"}),
        ("Bash", {"command": "git push"}),
    ]
    assert [allowed(tool, **given) for tool, given in asked] == [True] * 5


def test_a_task_may_hold_several_issues(allowed: Callable[..., bool]) -> None:
    subject = "Task #1 · Mend #70 and #71"
    asked = [
        ("TaskCreate", {"subject": subject}),
        ("TaskUpdate", {"taskId": "1", "subject": subject}),
    ]
    assert [allowed(tool, **given) for tool, given in asked] == [True, True]


def test_an_issue_filed_along_the_way_is_recorded(
    claude_code: Callable[..., list[str]], project: Path, git: Callable[..., str], scratch: Path
) -> None:
    git(project, "remote", "set-url", "origin", "git@github.com:deltahdl/deltahdl.git")
    claude_code(
        "PostToolUse", "Bash", tool_name="Bash",
        tool_input={"command": "gh issue create --title 'A slice crashes'"},
        tool_response={"stdout": "https://github.com/deltahdl/deltahdl/issues/71\n"},
    )
    assert (scratch / "findings.txt").read_text() == "71\n"


def test_an_issue_is_labelled_once_a_file_is_changed_for_it(
    claude_code: Callable[..., list[str]], project: Path, program: Callable[[str, str], Path],
    listed: Callable[..., None], tmp_path: Path,
) -> None:
    listed(1, "Task #1 · Mend #70")
    blockers: dict[str, Any] = {"nodes": [], "pageInfo": {"hasNextPage": False}}
    bare = {"state": "OPEN", "labels": {"nodes": []}, "blockedBy": blockers}
    held, edits = json.dumps({"data": {"repository": {"i70": bare}}}), tmp_path / "edits.txt"
    program("gh", f"""
if sys.argv[1] == "issue":
    open({str(edits)!r}, "a").write(" ".join(sys.argv[1:]))
else:
    print({held!r})
""")
    path = project / "README.md"
    path.write_text("Changed.\n")
    claude_code("PostToolUse", "Edit", tool_name="Edit", tool_input={"file_path": str(path)})
    assert edits.read_text() == "issue edit 70 --add-label already started"


@pytest.mark.parametrize("name", SKILLS)
def test_a_skill_is_short_enough_to_outlive_a_compaction_whole(name: str) -> None:
    assert len((CLAUDE / "skills" / name / "SKILL.md").read_text()) < KEPT_OF_A_SKILL


def test_after_a_push_claude_is_told_to_watch_its_runs(
    claude_code: Callable[..., list[str]], push_nothing: Callable[[], str]
) -> None:
    sha = push_nothing()
    said = claude_code(
        "PostToolUse", "Bash", tool_name="Bash", tool_input={"command": "git push origin main"}
    )
    told = [json.loads(each)["hookSpecificOutput"]["additionalContext"] for each in said if each]
    assert told == [rules.WATCH_RULES.format(sha=sha)]


@pytest.mark.parametrize(
    ("summary", "status"), [("- To file: a slice crashes", 2), ("- #5 waits for its run", 0)]
)
def test_a_finding_left_in_a_summary_wakes_claude(
    project: Path, summary: str, status: int
) -> None:
    done = subprocess.run(
        ["bash", "-c", SUMMARY],
        input=json.dumps({"hook_event_name": "PostCompact", "compact_summary": summary}),
        capture_output=True,
        text=True,
        check=False,
        env={**os.environ, "CLAUDE_PROJECT_DIR": str(project)},
    )
    assert (done.returncode, summary in done.stderr) == (status, status == 2)
