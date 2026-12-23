import json
import os
import re
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

CLAUDE = Path(__file__).resolve().parents[3]
SETTINGS = json.loads((CLAUDE / "settings.json").read_text())["hooks"]
MAIN = "src/main.cpp"
SHOWN = (
    "=== IEEE 1800-2023 §6.18 A title (part 1 of 1)\nA line\n[lrm-read 1800-2023 6.18 part 1/1"
    " lines 1]\n"
)
DECLARED = "[lrm-work 1800-2023 6.18]\n"
COMMANDS = [(event, entry["matcher"] if "matcher" in entry else "", hook["command"])
            for event, entries in SETTINGS.items() for entry in entries for hook in entry["hooks"]]


@pytest.fixture(name="project")
def fixture_project(repository: Path) -> Path:
    shutil.copytree(
        CLAUDE / "hooks", repository / ".claude/hooks", ignore=shutil.ignore_patterns("__pycache__")
    )
    return repository


@pytest.fixture(name="start")
def fixture_start(
    project: Path, scratch: Path, tmp_path: Path
) -> Callable[[str, dict[str, Any]], str]:
    cache = tmp_path / "home/.cache/deltahdl-lrm"
    cache.mkdir(parents=True)
    (cache / "1800-2023.index.json").write_text(json.dumps({"6.18": {}}))
    transcript = tmp_path / "transcript.jsonl"
    transcript.touch()

    def run(command: str, event: dict[str, Any]) -> str:
        environment = {
            **os.environ,
            "CLAUDE_PROJECT_DIR": str(project),
            "HOME": str(tmp_path / "home"),
        }
        sent = {
            "cwd": str(project),
            "scratchpad_dir": str(scratch),
            "transcript_path": str(transcript),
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
) -> None:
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
    steps.append(allowed("Edit", file_path=path, old_string="0", new_string="1"))
    (project / MAIN).write_text("int main() { return 1; }\n")
    git(project, "add", MAIN)
    steps.append(allowed("Bash", command="git commit -m 'Change it'"))
    steps.append(allowed("Bash", command="git commit -m 'Change it as §6.18 has it'"))
    steps.append(allowed("Edit", file_path=path, old_string="1", new_string="0"))
    assert steps == [False, True, False, True, False]


def test_an_agent_reads_and_changes_nothing(allowed: Callable[..., bool]) -> None:
    asked = [
        ("Read", {"file_path": MAIN}),
        ("Bash", {"command": f"cat {MAIN}"}),
        ("Bash", {"command": f"rm {MAIN}"}),
        ("Edit", {"file_path": MAIN}),
    ]
    assert (
        [allowed(tool, agent_id="a1", **given) for tool, given in asked]
        == [True, True, False, False]
    )


def test_a_broken_hook_refuses_its_calls_until_it_is_repaired(
    allowed: Callable[..., bool], project: Path
) -> None:
    for name in ("guard_bash.py", "guard_edit.py"):
        (project / ".claude/hooks" / name).write_text("a = (")
    asked = [("Bash", {"command": "ls"}), ("Edit", {"file_path": str(project / MAIN)}),
             ("Edit", {"file_path": str(project / ".claude/hooks/guard_bash.py")})]
    assert [allowed(tool, **given) for tool, given in asked] == [False, False, True]


@pytest.mark.usefixtures("ci_runs")
def test_only_issues_are_worked_while_ci_runs_but_for_what_the_user_asks(
    claude_code: Callable[..., list[str]], allowed: Callable[..., bool], tmp_path: Path
) -> None:
    queued = {"type": "queue-operation", "operation": "enqueue", "content": "List the issues"}
    transcript = tmp_path / "transcript.jsonl"
    steps = []
    for prompt in ("Carry on with the work in hand: read it", "List the issues"):
        claude_code("UserPromptSubmit", "", prompt=prompt)
        steps.append(allowed("Bash", command="gh issue comment 5 --body Shown"))
        steps.append(allowed("Bash", command="git fetch"))
    for rows in (json.dumps(queued), ""):
        transcript.write_text(rows)
        claude_code("Stop", "")
        steps.append(allowed("Bash", command="git fetch"))
    assert steps == [True, False, True, True, True, False]


def test_autopilot_holds_the_turn_open_until_its_list_is_empty(
    claude_code: Callable[..., list[str]],
    start: Callable[[str, dict[str, Any]], str],
    program: Callable[[str, str], Path],
    scratch: Path,
    tmp_path: Path,
) -> None:
    listed = tmp_path / "listed.json"
    program("gh", f"print(open({str(listed)!r}).read() if sys.argv[1] == 'issue' else '[]')")
    start(
        f'python3 "$CLAUDE_PROJECT_DIR/.claude/hooks/autopilot.py" start --scratch "{scratch}"'
        " --form bylabel --label memories",
        {},
    )
    listed.write_text('[{"number": 7}]')
    answers = claude_code("Stop", "")
    listed.write_text("[]")
    answers += claude_code("Stop", "") + claude_code("Stop", "")
    assert [json.loads(answer)["reason"].split(". ")[0] for answer in answers] == [
        "Autopilot (bylabel) has work left: #7",
        "Autopilot (bylabel) is finished: nothing it covers is left open",
    ]
