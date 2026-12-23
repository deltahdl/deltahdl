import json
import os
import shutil
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import citations
import guard_bash
import rules

MAIN = "src/main.cpp"
UNIT = "test/src/unit/test_main.cpp"
CITED = "Change it\n\nUnder §6.18 a name needs a declaration.\n"
pytestmark = pytest.mark.usefixtures("clauses")


@pytest.fixture(name="bash")
def fixture_bash(
    answer: Callable[..., dict[str, Any]], repository: Path, scratch: Path
) -> Callable[..., dict[str, Any]]:
    def run(command: str, **more: Any) -> dict[str, Any]:
        event = {
            "tool_name": "Bash",
            "cwd": str(repository),
            "scratchpad_dir": str(scratch),
            "tool_input": {"command": command},
        }
        return answer("guard_bash.py", {**event, **more})

    return run


@pytest.fixture(name="reasons")
def fixture_reasons(bash: Callable[..., dict[str, Any]]) -> Callable[..., str]:
    def run(command: str, **more: Any) -> str:
        return str(bash(command, **more).get("permissionDecisionReason", ""))

    return run


@pytest.fixture(name="commit")
def fixture_commit(
    reasons: Callable[..., str], repository: Path, git: Callable[..., str]
) -> Callable[..., str]:
    def run(
        files: dict[str, str | None],
        message: str = "Change it",
        command: str = "git commit -F - <<'EOF'\n{}\nEOF",
    ) -> str:
        for name, text in files.items():
            if text is None:
                (repository / name).unlink()
            else:
                (repository / name).parent.mkdir(parents=True, exist_ok=True)
                (repository / name).write_text(text)
        git(repository, "add", "--all")
        return reasons(command.format(message))

    return run


@pytest.fixture(name="committed")
def fixture_committed(
    commit: Callable[..., str], repository: Path, git: Callable[..., str]
) -> Callable[[str, str, str], None]:
    def run(name: str, text: str, message: str) -> None:
        commit({name: text})
        git(repository, "commit", "--quiet", "--message", message)

    return run


@pytest.mark.parametrize("command", ["ls", "gh run list", ""])
def test_an_ordinary_command_gets_no_answer(
    bash: Callable[..., dict[str, Any]], command: str
) -> None:
    assert bash(command) == {}


def test_an_agents_command_is_left_to_the_agent_hook(bash: Callable[..., dict[str, Any]]) -> None:
    assert bash(f"rm {MAIN}", agent_id="a1") == {}


def test_a_change_to_a_source_file_is_refused_until_a_clause_is_declared(
    reasons: Callable[..., str],
) -> None:
    assert f"which writes {MAIN}, changes deltahdl, and no clause is declared" in reasons(
        f"rm {MAIN}"
    )


def test_a_change_to_a_source_file_is_allowed_once_a_clause_is_declared(
    bash: Callable[..., dict[str, Any]], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18")
    assert bash(f"sed -i '' s/0/1/ {MAIN}") == {
        "hookEventName": "PreToolUse",
        "additionalContext": rules.SRC_RULES,
    }


def test_the_rules_for_a_file_are_shown_once(
    bash: Callable[..., dict[str, Any]], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18")
    bash(f"sed -i '' s/0/1/ {MAIN}")
    assert bash(f"sed -i '' s/0/1/ {MAIN}") == {}


@pytest.mark.parametrize("command", ["rm $D/main.cpp", "cd $D; rm main.cpp"])
def test_a_path_the_hook_cannot_tell_is_refused_with_what_to_write(
    reasons: Callable[..., str], command: str
) -> None:
    assert reasons(command).endswith(guard_bash.WRITE_IT_OUT)


def test_a_command_is_read_from_the_folder_claude_code_names(
    reasons: Callable[..., str], repository: Path
) -> None:
    assert f"which writes {MAIN}," in reasons("rm main.cpp", cwd=str(repository / "src"))


def test_a_path_the_hook_cannot_tell_is_allowed_once_a_clause_is_declared(
    bash: Callable[..., dict[str, Any]], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18")
    assert bash("rm $D/main.cpp") == {}


def test_only_the_first_files_of_a_long_list_are_named(reasons: Callable[..., str]) -> None:
    assert "src/5.cpp and 2 more, changes deltahdl" in reasons(
        "rm " + " ".join(f"src/{n}.cpp" for n in range(8))
    )


def test_a_list_that_just_fits_is_named_whole(reasons: Callable[..., str]) -> None:
    assert "src/5.cpp, changes deltahdl" in reasons(
        "rm " + " ".join(f"src/{n}.cpp" for n in range(6))
    )


def test_a_citation_outside_the_source_files_is_not_checked(commit: Callable[..., str]) -> None:
    assert commit({"README.md": 'Subclause("99.9")\n'}) == ""


@pytest.mark.parametrize(
    ("command", "refused"),
    [
        ("git apply change.patch", True),
        ("git -C src apply ../change.patch", True),
        ("cd src; git apply ../change.patch", True),
        ("git apply notes.patch", False),
        ("patch README.md change.patch", True),
        ("patch -p1 < change.patch", True),
        ("patch -p1 -i change.patch", True),
    ],
)
def test_a_patch_file_is_read_for_the_files_it_changes(
    reasons: Callable[..., str], repository: Path, command: str, refused: bool
) -> None:
    (repository / "change.patch").write_text(f"--- a/{MAIN}\n+++ b/{MAIN}\n")
    (repository / "notes.patch").write_text("--- a/README.md\n+++ b/README.md\n")
    assert bool(reasons(command)) is refused


def test_a_commit_is_shown_its_rules(
    bash: Callable[..., dict[str, Any]], repository: Path, git: Callable[..., str]
) -> None:
    (repository / "README.md").write_text("Changed.\n")
    git(repository, "add", "README.md")
    assert (
        bash("git commit -m 'Change it'")["additionalContext"]
        == f"{rules.COMMIT_RULES}\n\n{rules.LRM_RULES}"
    )


def test_a_commit_that_closes_an_issue_by_keyword_is_refused(commit: Callable[..., str]) -> None:
    assert "closes issue #12 by keyword" in commit({"README.md": "Changed.\n"}, "Fixes #12")


@pytest.mark.parametrize(
    ("files", "expected"),
    [
        (
            {MAIN: "int main() { return 0; }  // why\n"},
            f"{MAIN}: the change adds comments on line(s) 1",
        ),
        ({MAIN: "int main()   { return 0; }\n"}, f"{MAIN} is not formatted"),
        ({"src/long.cpp": "int a;\n" * 1001}, "src/long.cpp has 1001 lines"),
        ({MAIN: "int main() { return 1; }\n"}, "no clause is declared for the change"),
        (
            {MAIN: 'auto a = Subclause("6.18");\n'},
            'src/main.cpp (Subclause("6.18")) cites §6.18, which has not been shown',
        ),
        (
            {MAIN: 'auto a = Subclause("99.9");\n'},
            "cites §99.9, which IEEE 1800-2023 does not have. Check the number",
        ),
        (
            {MAIN: 'auto a = Subclause("5.3");\n'},
            "IEEE 1800.2-2020 has it: cite it as 1800.2-2020 §5.3",
        ),
    ],
)
def test_a_commit_is_refused_for_what_its_files_hold(
    commit: Callable[..., str], files: dict[str, Any], expected: str
) -> None:
    assert expected in commit(files)


def test_a_commit_that_cites_its_declared_clause_is_allowed(
    commit: Callable[..., str], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18")
    assert commit({MAIN: "int main() { return 1; }\n"}, CITED) == ""


def test_a_commit_uses_up_its_declaration(
    commit: Callable[..., str], declare: Callable[..., dict[str, Any]]
) -> None:
    event = declare("6.18")
    commit({MAIN: "int main() { return 1; }\n"}, CITED)
    assert citations.declared(event) == set()


def test_a_commit_that_leaves_out_its_declared_clause_is_refused(
    commit: Callable[..., str], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18", "26.3")
    assert "does not cite the declared §26.3" in commit({MAIN: "int main() { return 1; }\n"}, CITED)


def test_a_commit_of_a_source_file_whose_message_cannot_be_read_is_refused(
    commit: Callable[..., str], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18")
    assert "its message could not be read" in commit(
        {MAIN: "int main() { return 1; }\n"}, command="git commit"
    )


@pytest.mark.parametrize("absolute", [True, False])
def test_the_message_may_be_in_a_file(
    commit: Callable[..., str], repository: Path, tmp_path: Path, absolute: bool
) -> None:
    name = str(tmp_path / "message.txt") if absolute else "message.txt"
    (tmp_path if absolute else repository).joinpath("message.txt").write_text("Fixes #12")
    assert "closes issue #12 by keyword" in commit(
        {"README.md": "Changed.\n"}, command=f"git commit -F {name}"
    )


@pytest.mark.parametrize(("command", "refused"), [
    ("git add -A && git commit -m a", True),
    ("git add --all && git commit -m a", True),
    ("git add -u && git commit -m a", True),
    ("git add --update && git commit -m a", True),
    ("git add . && git commit -m a", True),
    ("git add src && git commit -m a", True),
    (f"git add {MAIN} && git commit -m a", True),
    ("git add /repository/src/main.cpp && git commit -m a", True),
    ("git add /elsewhere/main.cpp && git commit -m a", False),
    ("git add -p README.md $D && git commit -m a", False),
    ("git commit -m a", False),
])
def test_a_commit_is_checked_with_the_files_it_adds_as_it_runs(
    reasons: Callable[..., str], repository: Path, command: str, refused: bool
) -> None:
    (repository / MAIN).write_text("int main()   { return 0; }\n")
    asked = command.replace("/repository", str(repository))
    assert (f"{MAIN} is not formatted" in reasons(asked)) is refused


def test_a_file_git_does_not_know_yet_is_checked_whole(
    reasons: Callable[..., str], repository: Path
) -> None:
    (repository / "scripts/new.py").write_text("A = 1\nB = 2  # why\n")
    assert "scripts/new.py: the change adds comments on line(s) 2" in reasons(
        "git add scripts/new.py && git commit -m a"
    )


def test_a_file_the_commit_deletes_has_nothing_to_check(
    reasons: Callable[..., str], repository: Path
) -> None:
    (repository / "README.md").unlink()
    assert reasons("git add README.md && git commit -m a") == ""


def test_files_that_cannot_be_read_from_the_command_are_refused(
    reasons: Callable[..., str],
) -> None:
    assert "The hook cannot split the arguments of git add 'a" in reasons(
        "git add 'a && git commit -m 'b c'"
    )


def test_a_lost_test_is_noted_beside_the_commit_rules(
    bash: Callable[..., dict[str, Any]],
    repository: Path,
    git: Callable[..., str],
    declare: Callable[..., dict[str, Any]],
) -> None:
    declare("6.18")
    (repository / UNIT).write_text("TEST(Main, DISABLED_Other) { EXPECT_EQ(1, 1); }\n")
    git(repository, "add", UNIT)
    assert (
        "loses test(s) Main.Returns" in bash(f"git commit -F - <<'EOF'\n{CITED}EOF")[
            "additionalContext"
        ]
    )


def test_a_mechanical_commit_needs_only_its_reason(
    commit: Callable[..., str], declare: Callable[..., dict[str, Any]]
) -> None:
    declare(reason="format it")
    assert (
        commit(
            {"src/spare.cpp": "#include <vector>\nstatic int Spare() { return 1; }\n"},
            "Format it\n\nNo clause: format it",
        )
        == ""
    )


@pytest.mark.parametrize(
    ("files", "message", "expected"),
    [
        (
            {"src/spare.cpp": "#include <vector>\nstatic int Spare() { return 1; }\n"},
            "Format it",
            "does not carry the line 'No clause: format it'",
        ),
        (
            {"src/spare.cpp": "static int Spare() { return 2; }\n"},
            "a\n\nNo clause: format it",
            "src/spare.cpp:1: changes 1 into 2. Declare",
        ),
        (
            {f"src/new{n}.cpp": "int a;\n" for n in range(8)},
            "a\n\nNo clause: format it",
            "src/new5.cpp: the commit adds the file, which is not a mechanical change; and 2 more",
        ),
    ],
)
def test_a_commit_declared_mechanical_is_held_to_it(
    commit: Callable[..., str],
    declare: Callable[..., dict[str, Any]],
    files: dict[str, Any],
    message: str,
    expected: str,
) -> None:
    declare(reason="format it")
    assert expected in commit(files, message)


def test_a_mechanical_commit_is_staged_first(
    reasons: Callable[..., str], repository: Path, declare: Callable[..., dict[str, Any]]
) -> None:
    declare(reason="format it")
    (repository / MAIN).write_text("#include <vector>\nint main() { return 0; }\n")
    assert f"The commit adds {MAIN} as it runs" in reasons(
        f"git add {MAIN} && git commit -m 'No clause: format it'"
    )


def test_a_formatter_that_fails_refuses_the_commit(
    commit: Callable[..., str], program: Callable[[str, str], Path]
) -> None:
    program("clang-format", "sys.stderr.write('no style')\nsys.exit(3)")
    assert "clang-format exited with status 3: no style" in commit(
        {MAIN: "int main() { return 1; }\n"}
    )


def test_a_formatter_that_is_missing_refuses_the_commit(
    commit: Callable[..., str], monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    (tmp_path / "only").mkdir()
    (tmp_path / "only/git").symlink_to(str(shutil.which("git")))
    monkeypatch.setenv("PATH", str(tmp_path / "only"))
    assert "clang-format is not on the PATH" in commit({MAIN: "int main() { return 1; }\n"})


def test_a_push_checks_every_commit_it_carries(
    committed: Callable[[str, str, str], None], reasons: Callable[..., str]
) -> None:
    committed("scripts/tool.py", "VALUE = 2  # why\n", "Fixes #12")
    assert [
        part in reasons("git push")
        for part in ("closes issue #12 by keyword", "scripts/tool.py: the change adds comments")
    ] == [True, True]


def test_a_push_with_no_upstream_is_compared_with_main(
    committed: Callable[[str, str, str], None],
    git: Callable[..., str],
    repository: Path,
    reasons: Callable[..., str],
) -> None:
    git(repository, "switch", "--quiet", "--create", "other")
    committed("README.md", "Changed.\n", "Fixes #12")
    assert "closes issue #12 by keyword" in reasons("git push origin other")


def test_a_commit_and_push_names_each_problem_once(
    committed: Callable[[str, str, str], None], commit: Callable[..., str]
) -> None:
    committed("scripts/tool.py", "VALUE = 2  # why\n", "Change it")
    told = commit({"scripts/tool.py": "VALUE = 3  # why\n"}, command="git commit -m a && git push")
    assert told.count("scripts/tool.py: the change adds comments") == 1


@pytest.fixture(name="verdict")
def fixture_verdict(
    repository: Path, committed: Callable[[str, str, str], None], git: Callable[..., str]
) -> Callable[..., None]:
    def leave(
        *names: str,
        message: str = "Change it",
        path: str = "src/spare.cpp",
        said: str = "it failed",
    ) -> None:
        failures = [{"name": name, "said": said, "charged": "a" * 40} for name in names]
        sha = git(repository, "rev-parse", "origin/main").strip()
        (repository / ".git/judge_run.json").write_text(
            json.dumps({"sha": sha, "failures": [], "gaps": [], "stops": failures})
        )
        committed(path, "static int Spare() { return 2; }\n", message)

    return leave


@pytest.mark.parametrize(
    ("message", "left"),
    [
        ("Change it", ["Suite.Case", "delta::Box::Area"]),
        ("Mend Suite.Case", []),
        ("Test delta::Box::Area", []),
        ("The user asked for this change", ["Suite.Case", "delta::Box::Area"]),
    ],
)
def test_after_a_red_verdict_a_push_names_a_failure_it_listed(
    verdict: Callable[..., None], reasons: Callable[..., str], message: str, left: list[str]
) -> None:
    verdict("Suite.Case", "delta::Box::Area", message=message)
    assert [line for line in reasons("git push").splitlines() if line.startswith("  ")] == [
        f"  {name}: it failed (charged to {'a' * 40})" for name in left
    ]


@pytest.mark.parametrize(
    ("path", "message", "refused"),
    [
        (MAIN, "Change it", True),
        (MAIN, "Mend Suite.Case", False),
        ("README.md", "Change it", False),
    ],
)
def test_after_a_red_verdict_a_commit_to_deltahdl_names_a_failure_it_listed(
    verdict: Callable[..., None],
    commit: Callable[..., str],
    path: str,
    message: str,
    refused: bool,
) -> None:
    verdict("Suite.Case")
    told = commit({path: "int main() { return 1; }\n"}, message)
    assert ("lists these failures, and this commit names none of them:" in told) is refused


@pytest.fixture(name="skipping")
def fixture_skipping(
    repository: Path, scratch: Path, committed: Callable[[str, str, str], None]
) -> Callable[[str], None]:
    def leave(label: str) -> None:
        stop = {"name": "Area", "said": "a", "charged": "b", "waits": {"#5": ["needs decision"]}}
        (repository / ".git/judge_run.json").write_text(json.dumps({"stops": [stop]}))
        (scratch / "autopilot.json").write_text(json.dumps({"skip_labels": [label]}))
        committed("src/spare.cpp", "static int Spare() { return 2; }\n", "Change it")

    return leave


@pytest.mark.parametrize("label", ["needs decision", "later"])
def test_a_failure_waiting_on_an_issue_autopilot_skips_holds_no_commit_or_push(
    skipping: Callable[[str], None],
    commit: Callable[..., str],
    reasons: Callable[..., str],
    label: str,
) -> None:
    skipping(label)
    told = [reasons("git push"), commit({MAIN: "int main() { return 1; }\n"}, "Change it")]
    assert ["names none of" in said for said in told] == [label == "later"] * 2


def test_one_gap_lets_a_commit_through_but_not_the_push_that_leaves_another_open(
    verdict: Callable[..., None], commit: Callable[..., str], reasons: Callable[..., str]
) -> None:
    verdict("Area", "Edge", message="Test Area", said="assert-coverage-unit-tests: line 3")
    committing = commit({MAIN: "int main() { return 1; }\n"}, "Test Edge")
    assert (
        "names none of them" in committing,
        "names 1 of the 2 coverage gaps" in reasons("git push"),
    ) == (False, True)


@pytest.mark.parametrize(("state", "refused"), [("OPEN", True), ("CLOSED", False)])
def test_a_batch_is_not_written_by_a_command_until_every_issue_is_settled(
    owing: Callable[[str], str],
    declare: Callable[..., dict[str, Any]],
    reasons: Callable[..., str],
    state: str,
    refused: bool,
) -> None:
    owing(state)
    declare("6.18")
    assert ("The 1 left: #5 (" in reasons(f"rm {MAIN}")) is refused


@pytest.mark.parametrize(("state", "refused"), [("OPEN", True), ("CLOSED", False)])
def test_a_batch_is_not_committed_until_every_issue_is_settled(
    owing: Callable[[str], str], commit: Callable[..., str], state: str, refused: bool
) -> None:
    owing(state)
    told = commit({MAIN: "int main() { return 1; }\n"}, "Test Area")
    assert ("The 1 left: #5 (" in told) is refused


@pytest.mark.usefixtures("ci_runs")
def test_only_a_push_is_refused_while_a_run_is_watched(
    verdict: Callable[..., None],
    declare: Callable[..., dict[str, Any]],
    commit: Callable[..., str],
    reasons: Callable[..., str],
) -> None:
    verdict("Suite.Case")
    declare("6.18")
    told = [reasons(command) for command in (f"rm {MAIN}", "sed -n 1p README.md", "bash x.sh")]
    told.append(commit({MAIN: "int main() { return 1; }\n"}, "Change it as §6.18 has it"))
    assert (told, reasons("git push")) == ([""] * 4, f"This push waits. {rules.CI_RULES}")


def test_a_commit_pushed_by_its_own_command_names_the_failures_it_mends(
    verdict: Callable[..., None], commit: Callable[..., str]
) -> None:
    verdict("Suite.Case", message="Mend Suite.Case")
    command = "git commit -F - <<'EOF' && git push origin main\n{}\nEOF"
    assert commit({"README.md": "Mended.\n"}, "Mend Suite.Case", command) == ""


def test_after_a_red_verdict_a_push_that_leaves_deltahdl_alone_goes_through(
    verdict: Callable[..., None], reasons: Callable[..., str]
) -> None:
    verdict("Suite.Case", path=".github/workflows/deltahdl.yml")
    assert reasons("git push") == ""


def test_after_a_clean_verdict_a_push_goes_through(
    verdict: Callable[..., None], reasons: Callable[..., str]
) -> None:
    verdict()
    assert reasons("git push") == ""


def test_a_red_verdict_holds_in_the_next_session(
    verdict: Callable[..., None], reasons: Callable[..., str], tmp_path: Path
) -> None:
    verdict("Suite.Case")
    reasons("git push")
    assert "  Suite.Case: it failed" in reasons(
        "git push", session_id="another", scratchpad_dir=str(tmp_path / "another")
    )


def test_a_verdict_that_cannot_be_read_refuses_the_push_and_says_why(
    verdict: Callable[..., None], reasons: Callable[..., str], repository: Path
) -> None:
    verdict("Suite.Case")
    (repository / ".git/judge_run.json").write_text('{"sha"')
    assert "judge_run.json, where judge_run.py keeps what its last verdict listed, cannot be" in (
        reasons("git push")
    )


def test_a_push_to_another_branch_goes_through_after_a_red_verdict(
    verdict: Callable[..., None], reasons: Callable[..., str]
) -> None:
    verdict("Suite.Case")
    assert reasons("git push origin HEAD:other") == ""


def test_git_failing_is_an_error_and_not_an_empty_answer(
    reasons: Callable[..., str], monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setenv("CLAUDE_PROJECT_DIR", str(tmp_path))
    monkeypatch.setenv("GIT_CEILING_DIRECTORIES", os.path.dirname(tmp_path))
    with pytest.raises(rules.GitFailed):
        reasons("git commit -m a")


def test_an_issue_is_shown_its_rules_once(bash: Callable[..., dict[str, Any]]) -> None:
    assert (
        [bash("gh issue view 5").get("additionalContext"), bash("gh issue view 5")]
        == [rules.ISSUE_RULES, {}]
    )
