from pathlib import Path

import pytest

import workflow_triggers

WORKFLOWS = Path(__file__).resolve().parents[5] / ".github/workflows"


@pytest.mark.parametrize("path", sorted(WORKFLOWS.glob("*.yml")), ids=lambda path: path.name)
def test_every_workflow_of_the_repository_is_read(path: Path) -> None:
    assert workflow_triggers.push_filter(path.read_text(), str(path))[0] != str(path)


@pytest.mark.parametrize(
    ("name", "file", "starts"),
    [
        ("claude_scripts", ".claude/scripts/judge_run.py", True),
        ("claude_scripts", ".claude/hooks/rules.py", False),
        ("claude_hooks", ".claude/hooks/rules.py", True),
        ("claude_hooks", "src/main.cpp", False),
        ("markdownlint", ".claude/memories/MEMORY.md", True),
        ("deltahdl", "src/main.cpp", True),
        ("deltahdl", "README.md", False),
    ],
)
def test_a_workflow_of_the_repository_starts_on_the_files_it_names(
    name: str, file: str, starts: bool
) -> None:
    path = WORKFLOWS / f"{name}.yml"
    push = workflow_triggers.push_filter(path.read_text(), str(path))[1]
    assert (workflow_triggers.watched(push, "main", [file]) == [file]) is starts
