from pathlib import Path

import pytest

import guard_agent

ROOT = Path("/work/repository")
LISTINGS = (
    "all",
    "column",
    "contains",
    "format",
    "list",
    "merged",
    "no-contains",
    "no-merged",
    "points-at",
    "remotes",
    "show-current",
    "sort",
    "verbose",
)


@pytest.mark.parametrize(
    "command",
    [
        *(f"git apply --{look} x" for look in ("check", "numstat", "stat", "summary")),
        *(f"git bisect {look}" for look in ("log", "view")),
        *(f"git {name}" for name in ("branch", "notes", "reflog", "remote", "submodule", "tag")),
        *(f"git {name} -{look}" for name in ("branch", "tag") for look in "lnrv"),
        *(f"git {name} --{look}" for name in ("branch", "tag") for look in LISTINGS),
        "git branch -a",
        *(f"git config {look} x" for look in ("--get", "--global --get", "-l", "get", "list")),
        "git config --list",
        "git config --global -l",
        "git config user.name",
        *(f"git notes {look}" for look in ("list", "show")),
        *(f"git remote {look}" for look in ("-v", "--verbose", "get-url x", "show x")),
        *(f"git submodule {look}" for look in ("status", "summary")),
        "git reflog -5",
        "git reflog show",
        *(
            f"git {name} {look}"
            for name in ("sparse-checkout", "stash", "worktree")
            for look in ("list", "show")
        ),
        *(
            f"git {option} push log"
            for option in ("-C", "-c", "--git-dir", "--namespace", "--work-tree")
        ),
    ],
)
def test_an_agent_may_ask_git_for_what_it_holds(command: str) -> None:
    assert not guard_agent.bash_problems(command, ROOT, ROOT)


@pytest.mark.parametrize(
    "command",
    [
        *(
            f"{name} x y"
            for name in (
                "add",
                "am",
                "apply",
                "bisect",
                "branch",
                "checkout",
                "checkout-index",
                "cherry-pick",
                "clean",
                "commit",
                "config",
                "filter-branch",
                "gc",
                "merge",
                "mv",
                "notes",
                "prune",
                "pull",
                "push",
                "read-tree",
                "rebase",
                "remote",
                "repack",
                "replace",
                "reset",
                "restore",
                "revert",
                "rm",
                "sparse-checkout",
                "stash",
                "submodule",
                "switch",
                "tag",
                "update-index",
                "update-ref",
                "worktree",
            )
        ),
        *(f"reflog {change}" for change in ("delete", "drop", "expire")),
        "branch -D x",
        "branch --no-track x",
        "config --global x y",
        "stash",
        "tag -a x",
    ],
)
def test_an_agent_may_change_nothing_that_git_holds(command: str) -> None:
    assert guard_agent.bash_problems(f"git {command}", ROOT, ROOT) == [f"git {command.split()[0]}"]


@pytest.mark.parametrize(
    "command",
    [
        *(
            f"gh x {look} y"
            for look in (
                "check",
                "checks",
                "diff",
                "download",
                "field-list",
                "get",
                "list",
                "status",
                "token",
                "verify",
                "view",
                "watch",
            )
        ),
        *(f"gh {name} x" for name in ("completion", "help", "search", "status", "version")),
        *(f"gh {name} clone x" for name in ("gist", "repo")),
        "gh issue",
        *(f"gh {option} a/b issue view 5" for option in ("-R", "--repo")),
    ],
)
def test_an_agent_may_ask_gh_for_what_github_holds(command: str) -> None:
    assert not guard_agent.bash_problems(command, ROOT, ROOT)


@pytest.mark.parametrize("option", ["-f", "-F", "--field", "--raw-field", "--input"])
def test_an_option_of_gh_api_that_sends_is_refused(option: str) -> None:
    assert guard_agent.bash_problems(f"gh api x {option} a", ROOT, ROOT) == ["gh api with POST"]


@pytest.mark.parametrize("checker", ["mypy", "py.test", "pylint", "pytest"])
@pytest.mark.parametrize("start", ["", "python3 -m ", "/x/bin/python -m ", "coverage run -m "])
def test_an_agent_leaves_the_checkers_to_ci(start: str, checker: str) -> None:
    assert guard_agent.bash_problems(f"{start}{checker} x", ROOT, ROOT) == [f"a run of {checker}"]


@pytest.mark.parametrize("script", ["autopilot.py", "local_build.py"])
@pytest.mark.parametrize("start", ["", "python3 ", "python3 -I "])
def test_an_agent_leaves_the_scripts_of_the_session_alone(start: str, script: str) -> None:
    assert guard_agent.bash_problems(f"{start}.claude/x/{script} sync", ROOT, ROOT) == [
        f"a run of {script}"
    ]


@pytest.mark.parametrize(
    "tool", ["Bash", "Glob", "Grep", "Read", "ToolSearch", "WebFetch", "WebSearch"]
)
def test_an_agent_may_use_every_tool_that_looks(tool: str) -> None:
    assert not guard_agent.agent_problems({"tool_name": tool, "cwd": str(ROOT)})


def test_an_agent_of_a_workflow_may_return_its_result() -> None:
    assert not guard_agent.agent_problems({"tool_name": "StructuredOutput", "cwd": str(ROOT)})


@pytest.mark.parametrize(
    "tool", ["Agent", "Edit", "EnterWorktree", "NotebookEdit", "TaskCreate", "TaskUpdate", "Write"]
)
def test_an_agent_may_use_no_tool_that_changes(tool: str) -> None:
    assert guard_agent.agent_problems({"tool_name": tool, "cwd": str(ROOT)})
