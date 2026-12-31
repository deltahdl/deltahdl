from pathlib import Path
from typing import Any

import pytest

import guard_agent

ROOT = Path("/work/repository")


@pytest.mark.parametrize(
    "command",
    [
        "",
        "sed -n 10,60p src/main.cpp",
        "git status --short",
        "for f in a b; do cat $f; done",
        "B=/tmp/x; ls $B | xargs grep foo",
        "awk '{print $1}' a | sort -u > /tmp/x",
        "echo $(git log -1) `date` <(ls)",
        "find . -name x -exec grep y {} +",
        "python3 -c 'print(1)'",
        "python3 - <<'EOF'\nprint(1)\nEOF",
        "python3 .claude/scripts/lrm.py related 6.18",
        "grep -rn pytest .github",
        "cat src/main.cpp 2>/dev/null | tee /tmp/x",
        "cp src/main.cpp /tmp",
        "git fetch origin",
        "git",
        "git --no-pager -c a=b log",
        "gh",
        "gh --version",
        "gh issue view --help",
    ],
)
def test_an_agent_may_look_and_compute_in_any_way(command: str) -> None:
    assert not guard_agent.bash_problems(command, ROOT, ROOT)


@pytest.mark.parametrize(
    "command",
    [
        "cd /tmp/x && git checkout -q abc && rm a.cpp",
        "cd /tmp/x\ncat > a.py <<'EOF'\nprint(1)\nEOF\npython3 a.py > out.txt",
        "cd /tmp/x || exit 1\ngit reset --hard",
        "cd /tmp/x || echo none > /tmp/err",
        "git -C /tmp/x reset --hard",
        "T=/tmp/x; git -C $T/copy reset --hard",
        "T=$(mktemp -d) && git clone -q . $T/x && cd $T/x && git checkout -q abc && rm a.cpp",
        "git -C $T stash",
        "OUT=/tmp/x; ls > ${OUT}_a.txt",
        "ls > $OUT",
        "ls > ''",
    ],
)
def test_an_agent_may_change_what_is_outside_the_repository(command: str) -> None:
    assert not guard_agent.bash_problems(command, ROOT, ROOT)


@pytest.mark.parametrize(("command", "expected"), [
    ("rm src/main.cpp", "a change to src/main.cpp"),
    ("sed -i '' s/a/b/ src/main.cpp", "a change to src/main.cpp"),
    ("R=/work/repository; mv $R/a /tmp", "a change to ${R}/a"),
    ("cp /tmp/a src", "a change to src"),
    ("cp -rt src /tmp/a", "a change to src"),
    ("cp --target src /tmp/a", "a change to src"),
    ("mv -tsrc /tmp/a", "a change to src"),
    ("mv --target-directory=/tmp /tmp/a", None),
    ("cp -r /tmp/repository ..", "a change to .."),
    ("touch docs/a", "a change to docs/a"),
    ("truncate -s 0 docs/a", "a change to docs/a"),
    ("ln -s /tmp/a", "a change to ."),
    ("install /tmp/a docs", "a change to docs"),
    ("ditto /tmp/a docs", "a change to docs"),
    ("rsync -a /tmp/a/ docs/", "a change to docs/"),
    ("dd if=/tmp/a of=docs/a", "a change to docs/a"),
    ("sort -o docs/a /tmp/a", "a change to docs/a"),
    ("split /tmp/a", "a change to xaa"),
    ("curl -o docs/a https://h/a", "a change to docs/a"),
    ("tar -xf /tmp/a.tar", "a change to ."),
    ("unzip /tmp/a.zip -d docs", "a change to docs"),
    ("ed docs/a", "a change to docs/a"),
    ("ex docs/a", "a change to docs/a"),
    ("vim docs/a", "a change to docs/a"),
    ("rsync -a src/ /tmp/copy/", None),
    ("git archive HEAD src | tar -x -C /tmp/x", None),
    ("cd /tmp; tar -xf a.tar", None),
    (f"cd /tmp; git --git-dir={ROOT}/.git --work-tree={ROOT} restore a", "git restore"),
    (f"cd /tmp; git --work-tree {ROOT} restore a", "git restore"),
    (f"cd /tmp; GIT_WORK_TREE={ROOT} git restore a", "git restore"),
    (f"cd /tmp; git --git-dir={ROOT}/.git reset x", "git reset"),
    (f"cd /tmp; GIT_DIR={ROOT}/.git git commit -m x", "git commit"),
    ("cd /tmp; git --git-dir=/tmp/y/.git --work-tree=/tmp/y reset --hard", None),
    ("cd /tmp; git --work-tree=$D reset --hard", None),
    ("cp -r /tmp/new/. ..", "a change to .."),
    ("D=/tmp/repository; cp -r $D ..", "a change to .."),
    ("rm -rf /work", "a change to /work"),
    ("mv ../repository /tmp", "a change to ../repository"),
    ("cp -r /tmp/other ..", None),
    ("rm -rf ../other", None),
    ("cp -r $D /tmp", None),
    ("cd $(mktemp -d) && cp -r /tmp/repository ..", None),
    ("rm ~nosuchuser/x", "a change to ~nosuchuser/x"),
    ("cd ~nosuchuser; rm x", "a change to x"),
    ("rm ~/x", None),
    ("> notes.txt", "a change to notes.txt"),
    ("cd src; echo x > a.cpp", "a change to a.cpp"),
    ("git commit -m x", "git commit"),
    ("timeout 5 git stash", "git stash"),
    ("echo $(git commit -m x)", "git commit"),
    ("git -C", None),
    ("git -C src add .", "git add"),
    ("cd src && git add .", "git add"),
    ("cd /tmp; ls; cd /work/repository; git add .", "git add"),
    ("git push", "git push"),
    ("git -C /tmp/x push origin main", "git push"),
    ("gh issue close 5", "gh issue close"),
    ("gh -R a/b issue close 5", "gh issue close"),
    ("gh issue --repo a/b close 5", "gh issue close"),
    ("gh issue close -R", "gh issue close"),
    ("gh label clone a/b", "gh label clone"),
    ("cmake --build x", "a build, a test run or a check left to CI"),
    ("clang-tidy x.cpp", "a build, a test run or a check left to CI"),
    ("echo 'a", guard_agent.UNREAD),
])
def test_what_changes_or_builds_something_is_named(command: str, expected: str | None) -> None:
    assert guard_agent.bash_problems(command, ROOT, ROOT) == ([expected] if expected else [])


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("rm ../WORK/docs/a", ["a change to ../WORK/docs/a"]),
        ("cd ../WORK; git reset a", ["git reset"]),
        ("rm ../other/a", []),
    ],
)
def test_the_repository_named_in_other_letter_case_is_the_repository(
    other_case: Path, command: str, expected: list[str]
) -> None:
    assert guard_agent.bash_problems(command, other_case, other_case) == expected


def test_every_problem_in_a_command_is_named_once() -> None:
    assert guard_agent.bash_problems("git add a; git add b; gh pr merge 5 > log", ROOT, ROOT) == [
        "git add",
        "a change to log",
        "gh pr merge",
    ]


@pytest.mark.parametrize(
    "command",
    [
        "gh api repos/o/r/issues",
        "gh api x -X GET",
        "gh api x --method=GET",
        "gh api x -XGET",
        "gh api x -X=GET",
        "gh api x -iX get",
        "gh api x -X HEAD",
        "gh api -X GET search/issues -f q=x",
        "gh api x -q.f",
        "gh api x -qX",
        "gh api x -H Accept:f",
        "gh api x -i --jq f",
        "gh api graphql -f query='query { viewer { login } }'",
    ],
)
def test_an_agent_may_ask_the_api_of_github(command: str) -> None:
    assert not guard_agent.bash_problems(command, ROOT, ROOT)


@pytest.mark.parametrize(("command", "method"), [
    ("gh api x -f a=b", "POST"),
    ("gh api x -if a=b", "POST"),
    ("gh api x -Fa=b", "POST"),
    ("gh api x --field=a", "POST"),
    ("gh api x -X DELETE", "DELETE"),
    ("gh api x -XPATCH", "PATCH"),
    ("gh api x -X=PUT", "PUT"),
    ("gh api x -iXPOST", "POST"),
    ("gh api x --method=put", "PUT"),
    ("gh api x --method DELETE", "DELETE"),
    ("gh api graphql -f query='mutation { x }'", "POST"),
])
def test_an_agent_may_send_nothing_through_the_api_of_github(command: str, method: str) -> None:
    assert guard_agent.bash_problems(command, ROOT, ROOT) == [f"gh api with {method}"]


@pytest.mark.parametrize(
    ("tool", "command", "told"),
    [
        ("Read", "", ""),
        ("Bash", "git status", ""),
        ("Bash", "git stash", "This command has git stash."),
        ("Bash", "git add a; git push", "This command has git add; git push."),
        ("TaskCreate", "", "and TaskCreate is none of them"),
        ("", "", "may use Bash, Edit, Glob, Grep, NotebookEdit, Read, StructuredOutput,"),
    ],
)
def test_an_agent_is_told_what_stays_with_the_session(tool: str, command: str, told: str) -> None:
    data: dict[str, Any] = {"tool_name": tool, "cwd": str(ROOT), "tool_input": {"command": command}}
    problems = guard_agent.agent_problems(data)
    assert told in problems[0] if told else not problems


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("sed -i '' s/a/b/ docs/a", []),
        ("echo x > docs/a", []),
        ("rm -rf docs", []),
        ("echo x > .github/a", []),
        ("echo x > .git/HEAD", ["a change to .git/HEAD"]),
        ("cd .git && echo x > HEAD", ["a change to HEAD"]),
        ("rm .git/index", ["a change to .git/index"]),
        ("rm -rf /work", ["a change to /work"]),
        ("git add docs", ["git add"]),
        ("gh issue close 5", ["gh issue close"]),
        ("cmake --build x", ["a build, a test run or a check left to CI"]),
    ],
)
def test_an_agent_that_edits_leaves_what_git_holds_alone(command: str, expected: list[str]) -> None:
    assert guard_agent.bash_problems(command, ROOT, ROOT, guard_agent.GIT) == expected


@pytest.mark.parametrize("key", ["file_path", "notebook_path"])
@pytest.mark.parametrize(("path", "refused"), [("docs/a", False), (".git/config", True)])
def test_an_agent_edits_every_file_but_those_of_git(
    monkeypatch: pytest.MonkeyPatch, key: str, path: str, refused: bool
) -> None:
    monkeypatch.setenv("CLAUDE_PROJECT_DIR", str(ROOT))
    data = {"tool_name": "Edit", "cwd": str(ROOT), "tool_input": {key: str(ROOT / path)}}
    assert bool(guard_agent.agent_problems(data)) is refused


@pytest.mark.parametrize(
    ("tool", "command", "told"),
    [
        ("Read", "", ""),
        ("Bash", "cat docs/a", ""),
        ("Bash", "rm docs/a", "This command has a change to docs/a."),
        ("Edit", "", "and Edit is none of them"),
    ],
)
def test_a_researcher_changes_nothing(tool: str, command: str, told: str) -> None:
    data: dict[str, Any] = {
        "agent_type": "researcher", "tool_name": tool, "cwd": str(ROOT),
        "tool_input": {"command": command},
    }
    problems = guard_agent.agent_problems(data)
    assert told in problems[0] if told else not problems


@pytest.mark.parametrize(
    ("tool_input", "refused"), [({}, False), ({"isolation": "worktree"}, True)]
)
def test_an_agent_is_started_only_where_the_hooks_see_it(
    tool_input: dict[str, Any], refused: bool
) -> None:
    assert bool(guard_agent.start_problems({"tool_input": tool_input})) is refused


@pytest.fixture(name="handed")
def fixture_handed(scratch: Path) -> Path:
    design = scratch / "readings/abc.sv"
    (scratch / "readings/a1").mkdir(parents=True)
    design.write_text("module top; endmodule\n")
    (scratch / "readings.jsonl").write_text("{}\n")
    return design


@pytest.mark.parametrize(
    ("command", "refused"),
    [
        ("python3 .claude/scripts/lrm.py show 6.18", False),
        ("python3 .claude/scripts/lrm.py search 'forward (type|typedef)'", False),
        ("python3 .claude/scripts/lrm.py related 6.18 --term '$unit'", False),
        ("python3 .claude/hooks/design_readings.py read x 'prints \"7\"' --clause 6.18", False),
        ("python3 .claude/scripts/lrm.py work 6.18", True),
        ("python3 .claude/hooks/design_readings.py hand --scratch x y", True),
        ("python3 .claude/scripts/lrm.py show 6.18; cat x", True),
        ("python3 .claude/scripts/lrm.py show 6.18 > x", True),
        ("python3 .claude/scripts/lrm.py show $(cat x)", True),
        ("python3 .claude/scripts/lrm.py show '6.18", True),
        ("build-local/out/src/deltahdl x.sv", True),
        ("", True),
    ],
)
def test_a_reader_asks_the_standard_alone(command: str, refused: bool) -> None:
    data = {
        "agent_type": "lrm-reader", "tool_name": "Bash", "tool_input": {"command": command}
    }
    assert bool(guard_agent.agent_problems(data)) is refused


@pytest.mark.parametrize(
    ("name", "refused"),
    [("readings/abc.sv", False), ("readings/none.sv", True), ("readings.jsonl", True)],
)
def test_a_reader_opens_only_what_it_was_handed(
    handed: Path, scratch: Path, name: str, refused: bool
) -> None:
    data = {
        "agent_type": "lrm-reader",
        "scratchpad_dir": str(handed.parents[1]),
        "tool_name": "Read",
        "tool_input": {"file_path": str(scratch / name)},
    }
    assert bool(guard_agent.agent_problems(data)) is refused


@pytest.mark.parametrize(
    ("kind", "prompt", "refused"),
    [
        ("lrm-reader", "{path}", False),
        ("lrm-reader", "{path}\n{path}\n", False),
        ("lrm-reader", "{path} prints 7", True),
        ("lrm-reader", "", True),
        ("researcher", "Find it", False),
    ],
)
def test_a_reader_is_told_nothing_but_the_paths(
    handed: Path, scratch: Path, kind: str, prompt: str, refused: bool
) -> None:
    given = {"subagent_type": kind, "prompt": prompt.format(path=handed)}
    data = {"scratchpad_dir": str(scratch), "tool_input": given}
    assert bool(guard_agent.start_problems(data)) is refused


@pytest.mark.usefixtures("handed")
@pytest.mark.parametrize(("to", "refused"), [("a1", True), ("a2", False), (None, False)])
def test_no_message_follows_a_reader(scratch: Path, to: str | None, refused: bool) -> None:
    data = {"scratchpad_dir": str(scratch), "tool_input": {"to": to}}
    assert bool(guard_agent.message_problems(data)) is refused


def test_a_reader_is_started_with_paths_only_where_there_is_a_scratchpad(handed: Path) -> None:
    given = {"subagent_type": "lrm-reader", "prompt": str(handed)}
    assert guard_agent.start_problems({"tool_input": given}) == [guard_agent.READER_IS_TOLD]


@pytest.mark.parametrize(("text", "expected"), [
    ("rm docs/a", ["a change to docs/a"]),
    ("cd docs && rm a", ["a change to /work/repository/docs/a"]),
    ("(cd /tmp/x) && rm a", ["a change to a"]),
    ("D=/tmp/x; cd $D; echo > a", []),
    ("if ls; then cd /tmp/x; fi; rm a", []),
    ("cd $1; rm a", []),
    ("rm /tmp/a", []),
])
def test_a_script_an_agent_runs_changes_nothing_of_the_repository(
    text: str, expected: list[str], tmp_path: Path
) -> None:
    (tmp_path / "a.sh").write_text(text)
    assert sorted(guard_agent.bash_problems(f"bash {tmp_path}/a.sh", ROOT, ROOT)) == expected


@pytest.mark.parametrize("form", [
    "bash -c '{}'",
    "bash <<'EOF'\n{}\nEOF",
    "eval {}",
    "python3 -c 'import os; os.system(\"{}\")'",
    "echo '{}' > /tmp/new.sh; bash /tmp/new.sh",
    "bash {folder}/a.sh",
    "{folder}/a.sh",
    "python3 {folder}/a.py",
])
@pytest.mark.parametrize(("said", "expected"), [
    ("git push origin main", ["git push"]),
    ("git add docs", ["git add"]),
    ("gh issue close 5", ["gh issue close"]),
    ("mypy docs", ["a run of mypy"]),
    ("git log -1", []),
    ("gh issue view 5", []),
    ("git -C /tmp/x commit -m a", []),
])
def test_a_text_an_agent_hands_on_is_held_to_the_same_rules(
    form: str, said: str, expected: list[str], tmp_path: Path
) -> None:
    (tmp_path / "a.sh").write_text(f"{said}\n")
    (tmp_path / "a.py").write_text(f"import subprocess\nsubprocess.run({said.split()})\n")
    command = form.replace("{folder}", str(tmp_path)).replace("{}", said)
    assert guard_agent.bash_problems(command, ROOT, ROOT) == expected
