import pytest

import guard_agent


@pytest.mark.parametrize(
    "command",
    [
        *(
            f"git {name}"
            for name in (
                "blame",
                "cat-file",
                "describe",
                "diff",
                "for-each-ref",
                "grep",
                "log",
                "ls-files",
                "ls-tree",
                "merge-base",
                "name-rev",
                "rev-list",
                "rev-parse",
                "shortlog",
                "show",
                "status",
            )
        ),
        *(
            f"git {option} log"
            for option in ("--no-pager", "-P", "--no-optional-locks", "--literal-pathspecs")
        ),
        *(f"gh issue {name}" for name in ("view", "list", "status")),
        *(f"gh pr {name}" for name in ("view", "list", "diff", "checks", "status")),
        *(f"gh run {name}" for name in ("view", "list")),
        *(f"gh release {name}" for name in ("view", "list")),
        "gh repo view",
        "gh label list",
    ],
)
def test_an_agent_may_use_every_git_and_gh_command_that_reads(command: str) -> None:
    assert not guard_agent.bash_problems(command)


@pytest.mark.parametrize(
    "command",
    [
        *(
            f"find . {action}"
            for action in (
                "-exec",
                "-execdir",
                "-ok",
                "-okdir",
                "-delete",
                "-fprint",
                "-fprint0",
                "-fprintf",
                "-fls",
            )
        ),
        *(f"gh api x {option} a" for option in ("-f", "-F", "--field", "--raw-field", "--input")),
        *(f"gh api x {option}=a" for option in ("-f", "-F", "--field", "--raw-field", "--input")),
        *(f"git grep {option} a" for option in ("--output", "-O", "--open-files-in-pager")),
        "sort --compress-program=a b",
        "gh issue view 5 -w",
    ],
)
def test_an_agent_may_use_no_option_that_writes(command: str) -> None:
    assert guard_agent.bash_problems(command)


@pytest.mark.parametrize(
    "program", ["env", "sudo", "command", "time", "nohup", "nice", "exec", "builtin"]
)
def test_an_agent_may_not_hide_a_program_behind_another(program: str) -> None:
    assert guard_agent.bash_problems(f"{program} rm x") == ["rm"]
