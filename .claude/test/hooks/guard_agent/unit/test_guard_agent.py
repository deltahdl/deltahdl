from typing import Any

import pytest

import guard_agent


@pytest.mark.parametrize(
    "command",
    [
        "grep '>' src/main.cpp",
        "grep -n foo src/main.cpp # note",
        "echo a#b; cat src/main.cpp",
        "cat src/main.cpp 2>/dev/null",
        "cat a 2>&1 | head",
        "for f in a b; do cat $f; done",
        "echo hi > /dev/null",
        "> /dev/null",
        "ls &",
        "git log -1",
        "git -C src --no-pager diff HEAD~1",
        "git show HEAD:src/main.cpp",
        "gh issue view 5",
        "gh search issues x",
        "gh api repos/o/r/issues",
        "gh api repos/o/r -X GET",
        "gh api x --method=GET",
        "gh api x -XGET",
        "python3 .claude/scripts/lrm.py show 6.18",
        "python3 .claude/scripts/lrm.py --doc 1800.2-2020 search x",
        "python3.15 lrm.py -v show 6.18",
        "python lrm.py show 6.18",
        "find src -name '*.cpp'",
        "sed -n 10,60p src/main.cpp",
        "cat a | sed -n '5p;10,$p'",
        "sort a",
        "sort -r a",
        "rg x",
        "uniq a",
        "cat <<'EOF'\n$(date)\nEOF",
        "",
    ],
)
def test_an_agent_may_read(command: str) -> None:
    assert not guard_agent.bash_problems(command)


@pytest.mark.parametrize(("command", "expected"), [
    ("rm x", "rm"),
    ("echo a # note\nrm x", "rm"),
    ("env rm x", "rm"),
    ("sudo -n rm x", "rm"),
    ("if true; then rm x; fi", "rm"),
    ("$C x", "a command named by a variable (${C})"),
    ("echo x > y", "output written to y"),
    ("X=1 ls", "the environment setting X=1"),
    ("git push", "git push"),
    ("git", "git with no subcommand"),
    ("git -C src", "git with no subcommand"),
    ("git -C", "git -C"),
    ("git --exec-path=x log", "git --exec-path=x"),
    ("git diff --output=x", "git diff --output=x"),
    ("gh issue close 5", "gh issue close"),
    ("gh issue", "gh issue"),
    ("gh issue view 5 --web", "gh with --web"),
    ("gh api x -f a=b", "gh api -f"),
    ("gh api x --field=a", "gh api --field=a"),
    ("gh api x -X POST", "gh api -X POST"),
    ("gh api x -X", "gh api -X"),
    ("gh api x --method=DELETE", "gh api --method=DELETE DELETE"),
    ("python3 x.py", "python3 with anything but .claude/scripts/lrm.py"),
    ("python3", "python3 with anything but .claude/scripts/lrm.py"),
    ("python3 lrm.py work 6.18", "lrm.py work"),
    ("python3 lrm.py", "lrm.py with no subcommand"),
    ("python3 lrm.py --doc", "lrm.py with no subcommand"),
    ("find src -delete", "find with an action that runs or writes"),
    ("sed s/a/b/ x", "sed that does more than print lines by number"),
    ("sed -n 1p -i x", "sed that does more than print lines by number"),
    ("sed -n 's/a/b/w c' x", "sed that does more than print lines by number"),
    ("sort a -o b", "sort with an output file"),
    ("sort --output=b a", "sort with an output file"),
    ("rg --pre x y", "rg with a preprocessor command"),
    ("uniq a b", "uniq with an output file"),
    ("echo 'a", "a command the hook cannot parse"),
])
def test_an_agent_may_not_run_anything_else(command: str, expected: str) -> None:
    assert guard_agent.bash_problems(command) == [expected]


@pytest.mark.parametrize(
    "command",
    [
        "env grep a b",
        "env -i grep a b",
        "env - grep a b",
        "time grep a b",
        "time -p grep a b",
        "nice grep a b",
        "command -v grep",
        "command -- grep a b",
        "exec grep a b",
        "nohup grep a b",
        "builtin echo a",
        "sudo -n grep a b",
        "env",
    ],
)
def test_an_agent_may_start_a_reading_program_through_another(command: str) -> None:
    assert not guard_agent.bash_problems(command)


@pytest.mark.parametrize(
    "command",
    [
        "gh api x -iq .f",
        "gh api x -q.f",
        "gh api x -qX",
        "gh api x -iXGET",
        "gh api x -X=GET",
        "gh api x -iX get",
        "gh api x -H Accept:f",
        "gh api x -HF",
        "gh issue view 5 -c",
        "gh issue view 5 -q.w",
        "gh issue list -lweb",
        "gh issue view 5 --jq .w",
        "git grep -n foo",
        "git grep -eO foo",
        "git grep -nA2 O",
        "git log --oneline",
        "git log -SOther",
        "git ls-files --others",
        "git log -- out",
        "sort -rn a",
        "sort --check a",
        "sort --reverse a",
        "sort --key=2 a",
        "rg -n x",
        "rg --heading x",
        "git grep -e -- x",
    ],
)
def test_an_option_that_only_looks_like_one_that_writes_is_allowed(command: str) -> None:
    assert not guard_agent.bash_problems(command)


@pytest.mark.parametrize(
    "command",
    [
        "gh api x -fa=b",
        "gh api x -Fa=b",
        "gh api x -if a=b",
        "gh api x -iFa=b",
        "gh api x -iXPOST",
        "gh api x -iX POST",
        "gh api x -X=POST",
        "gh api x -XPATCH",
        "gh api graphql -fquery=x",
        "gh issue view 5 -cw",
        "gh issue view 5 -wc",
        "gh issue view 5 --web=true",
        "gh pr list -dw",
        "git grep --open=cat x",
        "git grep --open-files=cat x",
        "git grep --op x",
        "git grep -nOcat x",
        "git grep -lO x",
        "git grep -Ocat x",
        "git diff --outp=x",
        "git log --out x",
        "git shortlog --outp=x",
        "sort --outputb a",
        "sort --out=b a",
        "sort --outp b a",
        "sort --o b a",
        "sort --comp=cat a",
        "sort --compress=cat a",
        "sort -ro b a",
        "sort -rob a",
        "rg --hostname-bin=x y",
        "rg --hostname-bin x y",
        "rg --pre=x y",
    ],
)
def test_an_option_that_writes_is_refused_however_it_is_spelled(command: str) -> None:
    assert guard_agent.bash_problems(command)


@pytest.mark.parametrize(("command", "expected"), [
    ("env -u grep rm x", ["env -u", "rm"]),
    ("env -u X rm x", ["env -u", "rm"]),
    ("env -iu grep rm x", ["env -iu", "rm"]),
    ("env --unset grep rm x", ["env --unset", "rm"]),
    ("env --unset=grep rm x", ["env --unset=grep", "rm"]),
    ("env -u X grep a b", ["env -u"]),
    ("env -S 'rm x' grep", ["env -S", "rm x"]),
    ("env --split-string='rm x' grep", ["env --split-string=rm x"]),
    ("sudo -u cat rm x", ["sudo -u", "rm"]),
    ("sudo --user cat rm x", ["sudo --user", "rm"]),
    ("exec -a cat rm x", ["exec -a", "rm"]),
    ("time -o cat rm x", ["time -o", "rm"]),
    ("time -o out grep a b", ["time -o"]),
    ("nice -n 5 rm x", ["nice -n", "rm"]),
    ("sudo env -u cat rm x", ["env -u", "rm"]),
])
def test_an_option_that_hides_the_program_is_refused(command: str, expected: list[str]) -> None:
    assert guard_agent.bash_problems(command) == expected


def test_every_problem_in_a_command_is_named() -> None:
    assert guard_agent.bash_problems("sudo A=1 rm x > y") == [
        "output written to y",
        "the environment setting A=1",
        "rm",
    ]


@pytest.mark.parametrize(
    "command", ["echo $(date)", "echo `date`", "cat <(date)", "cat <<EOF\n$(date)\nEOF"]
)
def test_an_agent_may_not_nest_a_command(command: str) -> None:
    assert guard_agent.bash_problems(command)[0].startswith(
        "a command substitution or process substitution"
    )


@pytest.mark.parametrize(
    ("data", "refused"),
    [
        ({"tool_name": "Read"}, False),
        ({"tool_name": "Edit"}, True),
        ({}, True),
        ({"tool_name": "Bash", "tool_input": {"command": "ls"}}, False),
        ({"tool_name": "Bash", "tool_input": {"command": "rm x"}}, True),
        ({"tool_name": "Bash"}, False),
    ],
)
def test_an_agent_is_held_to_the_reading_tools(data: dict[str, Any], refused: bool) -> None:
    assert bool(guard_agent.agent_tool_problems(data)) is refused


@pytest.mark.parametrize(
    ("tool_input", "refused"), [({}, False), ({"isolation": "worktree"}, True)]
)
def test_an_agent_is_started_only_where_the_hooks_hold_it(
    tool_input: dict[str, Any], refused: bool
) -> None:
    assert bool(guard_agent.agent_call_problems(tool_input)) is refused
