import os
import shutil

import pytest

import citations
import guard_bash
import rules

MAIN = "src/main.cpp"
UNIT = "test/src/unit/test_main.cpp"
CITED = "Change it\n\nUnder §6.18 a name needs a declaration.\n"


@pytest.fixture()
def bash(answer, repository, scratch):
    def run(command, **more):
        event = {"tool_name": "Bash", "cwd": str(repository), "scratchpad_dir": str(scratch), "tool_input": {"command": command}}
        return answer("guard_bash.py", {**event, **more})

    return run


@pytest.fixture()
def reasons(bash):
    def run(command, **more):
        return bash(command, **more).get("permissionDecisionReason", "")

    return run


@pytest.fixture()
def commit(reasons, repository, git):
    def run(files, message="Change it", command="git commit -F - <<'EOF'\n{}\nEOF"):
        for name, text in files.items():
            if text is None:
                (repository / name).unlink()
            else:
                (repository / name).parent.mkdir(parents=True, exist_ok=True)
                (repository / name).write_text(text)
        git(repository, "add", "--all")
        return reasons(command.format(message))

    return run


@pytest.mark.parametrize("command", ["ls", "gh run list", ""])
def test_an_ordinary_command_gets_no_answer(bash, command):
    assert bash(command) == {}


def test_an_agents_command_is_left_to_the_agent_hook(bash):
    assert bash(f"rm {MAIN}", agent_id="a1") == {}


def test_a_change_to_a_source_file_is_refused_until_a_clause_is_declared(reasons, clauses):
    assert f"which writes {MAIN}, changes deltahdl, and no clause is declared" in reasons(f"rm {MAIN}")


def test_a_change_to_a_source_file_is_allowed_once_a_clause_is_declared(bash, declare):
    declare("6.18")
    assert bash(f"sed -i '' s/0/1/ {MAIN}") == {"hookEventName": "PreToolUse", "additionalContext": rules.SRC_RULES}


def test_the_rules_for_a_file_are_shown_once(bash, declare):
    declare("6.18")
    bash(f"sed -i '' s/0/1/ {MAIN}")
    assert bash(f"sed -i '' s/0/1/ {MAIN}") == {}


@pytest.mark.parametrize("command", ["rm $D/main.cpp", "cd $D; rm main.cpp"])
def test_a_path_the_hook_cannot_tell_is_refused_with_what_to_write(reasons, clauses, command):
    assert reasons(command).endswith(guard_bash.WRITE_IT_OUT)


def test_a_command_is_read_from_the_folder_claude_code_names(reasons, repository, clauses):
    assert f"which writes {MAIN}," in reasons("rm main.cpp", cwd=str(repository / "src"))


def test_a_path_the_hook_cannot_tell_is_allowed_once_a_clause_is_declared(bash, declare):
    declare("6.18")
    assert bash("rm $D/main.cpp") == {}


def test_only_the_first_files_of_a_long_list_are_named(reasons, clauses):
    assert "src/5.cpp and 2 more, changes deltahdl" in reasons("rm " + " ".join(f"src/{n}.cpp" for n in range(8)))


def test_a_list_that_just_fits_is_named_whole(reasons, clauses):
    assert "src/5.cpp, changes deltahdl" in reasons("rm " + " ".join(f"src/{n}.cpp" for n in range(6)))


def test_a_citation_outside_the_source_files_is_not_checked(commit, clauses):
    assert commit({"README.md": 'Subclause("99.9")\n'}) == ""


@pytest.mark.parametrize(("command", "refused"), [
    ("git apply change.patch", True), ("git -C src apply ../change.patch", True), ("cd src; git apply ../change.patch", True),
    ("git apply notes.patch", False), ("patch README.md change.patch", True), ("patch -p1 < change.patch", True), ("patch -p1 -i change.patch", True),
])
def test_a_patch_file_is_read_for_the_files_it_changes(reasons, repository, clauses, command, refused):
    (repository / "change.patch").write_text(f"--- a/{MAIN}\n+++ b/{MAIN}\n")
    (repository / "notes.patch").write_text("--- a/README.md\n+++ b/README.md\n")
    assert bool(reasons(command)) is refused


def test_a_commit_is_shown_its_rules(bash, repository, git):
    (repository / "README.md").write_text("Changed.\n")
    git(repository, "add", "README.md")
    assert bash("git commit -m 'Change it'")["additionalContext"] == f"{rules.COMMIT_RULES}\n\n{rules.LRM_RULES}"


def test_a_commit_that_closes_an_issue_by_keyword_is_refused(commit):
    assert "closes issue #12 by keyword" in commit({"README.md": "Changed.\n"}, "Fixes #12")


@pytest.mark.parametrize(("files", "expected"), [
    ({MAIN: "int main() { return 0; }  // why\n"}, f"{MAIN}: the change adds comments on line(s) 1"),
    ({MAIN: "int main()   { return 0; }\n"}, f"{MAIN} is not formatted"),
    ({"src/long.cpp": "int a;\n" * 1001}, "src/long.cpp has 1001 lines"),
    ({MAIN: "int main() { return 1; }\n"}, "no clause is declared for the change"),
    ({MAIN: 'auto a = Subclause("6.18");\n'}, 'src/main.cpp (Subclause("6.18")) cites §6.18, which has not been shown'),
    ({MAIN: 'auto a = Subclause("99.9");\n'}, "cites §99.9, which IEEE 1800-2023 does not have. Check the number"),
    ({MAIN: 'auto a = Subclause("5.3");\n'}, "IEEE 1800.2-2020 has it: cite it as 1800.2-2020 §5.3"),
])
def test_a_commit_is_refused_for_what_its_files_hold(commit, clauses, files, expected):
    assert expected in commit(files)


def test_a_commit_that_cites_its_declared_clause_is_allowed(commit, declare):
    declare("6.18")
    assert commit({MAIN: "int main() { return 1; }\n"}, CITED) == ""


def test_a_commit_uses_up_its_declaration(commit, declare):
    event = declare("6.18")
    commit({MAIN: "int main() { return 1; }\n"}, CITED)
    assert citations.declared(event) == set()


def test_a_commit_that_leaves_out_its_declared_clause_is_refused(commit, declare):
    declare("6.18", "26.3")
    assert "does not cite the declared §26.3" in commit({MAIN: "int main() { return 1; }\n"}, CITED)


def test_a_commit_of_a_source_file_whose_message_cannot_be_read_is_refused(commit, declare):
    declare("6.18")
    assert "its message could not be read" in commit({MAIN: "int main() { return 1; }\n"}, command="git commit")


@pytest.mark.parametrize("absolute", [True, False])
def test_the_message_may_be_in_a_file(commit, repository, tmp_path, absolute):
    name = str(tmp_path / "message.txt") if absolute else "message.txt"
    (tmp_path if absolute else repository).joinpath("message.txt").write_text("Fixes #12")
    assert "closes issue #12 by keyword" in commit({"README.md": "Changed.\n"}, command=f"git commit -F {name}")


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
def test_a_commit_is_checked_with_the_files_it_adds_as_it_runs(reasons, repository, clauses, command, refused):
    (repository / MAIN).write_text("int main()   { return 0; }\n")
    asked = command.replace("/repository", str(repository))
    assert (f"{MAIN} is not formatted" in reasons(asked)) is refused


def test_a_file_git_does_not_know_yet_is_checked_whole(reasons, repository, clauses):
    (repository / "scripts/new.py").write_text("A = 1\nB = 2  # why\n")
    assert "scripts/new.py: the change adds comments on line(s) 2" in reasons("git add scripts/new.py && git commit -m a")


def test_a_file_the_commit_deletes_has_nothing_to_check(reasons, repository):
    (repository / "README.md").unlink()
    assert reasons("git add README.md && git commit -m a") == ""


def test_files_that_cannot_be_read_from_the_command_are_refused(reasons):
    assert "The hook cannot split the arguments of git add 'a" in reasons("git add 'a && git commit -m 'b c'")


def test_a_lost_test_is_noted_beside_the_commit_rules(bash, repository, git, declare):
    declare("6.18")
    (repository / UNIT).write_text("TEST(Main, DISABLED_Other) { EXPECT_EQ(1, 1); }\n")
    git(repository, "add", UNIT)
    assert "loses test(s) Main.Returns" in bash(f"git commit -F - <<'EOF'\n{CITED}EOF")["additionalContext"]


def test_a_mechanical_commit_needs_only_its_reason(commit, declare):
    declare(reason="format it")
    assert commit({"src/spare.cpp": "#include <vector>\nstatic int Spare() { return 1; }\n"}, "Format it\n\nNo clause: format it") == ""


@pytest.mark.parametrize(("files", "message", "expected"), [
    ({"src/spare.cpp": "#include <vector>\nstatic int Spare() { return 1; }\n"}, "Format it", "does not carry the line 'No clause: format it'"),
    ({"src/spare.cpp": "static int Spare() { return 2; }\n"}, "a\n\nNo clause: format it", "src/spare.cpp:1: changes 1 into 2. Declare"),
    ({f"src/new{n}.cpp": "int a;\n" for n in range(8)}, "a\n\nNo clause: format it", "src/new5.cpp: the commit adds the file, which is not a "
                                                                                     "mechanical change; and 2 more"),
])
def test_a_commit_declared_mechanical_is_held_to_it(commit, declare, files, message, expected):
    declare(reason="format it")
    assert expected in commit(files, message)


def test_a_mechanical_commit_is_staged_first(reasons, repository, declare):
    declare(reason="format it")
    (repository / MAIN).write_text("#include <vector>\nint main() { return 0; }\n")
    assert f"The commit adds {MAIN} as it runs" in reasons(f"git add {MAIN} && git commit -m 'No clause: format it'")


@pytest.mark.parametrize(("status", "expected"), [(3, "clang-format exited with status 3: no style"), (None, "clang-format is not on the PATH")])
def test_a_formatter_that_cannot_answer_refuses_the_commit(commit, clauses, program, monkeypatch, tmp_path, status, expected):
    if status is None:
        only = tmp_path / "only"
        only.mkdir()
        (only / "git").symlink_to(shutil.which("git"))
        monkeypatch.setenv("PATH", str(only))
    else:
        program("clang-format", f"sys.stderr.write('no style')\nsys.exit({status})")
    assert expected in commit({MAIN: "int main() { return 1; }\n"})


def test_a_push_checks_every_commit_it_carries(commit, git, repository, reasons):
    commit({"scripts/tool.py": "VALUE = 2  # why\n"})
    git(repository, "commit", "--quiet", "--message", "Fixes #12")
    assert [part in reasons("git push") for part in ("closes issue #12 by keyword", "scripts/tool.py: the change adds comments")] == [True, True]


def test_a_push_with_no_upstream_is_compared_with_main(commit, git, repository, reasons):
    git(repository, "switch", "--quiet", "--create", "other")
    commit({"README.md": "Changed.\n"})
    git(repository, "commit", "--quiet", "--message", "Fixes #12")
    assert "closes issue #12 by keyword" in reasons("git push origin other")


def test_a_commit_and_push_names_each_problem_once(commit, git, repository, reasons):
    commit({"scripts/tool.py": "VALUE = 2  # why\n"})
    git(repository, "commit", "--quiet", "--message", "Change it")
    (repository / "scripts/tool.py").write_text("VALUE = 3  # why\n")
    git(repository, "add", "scripts/tool.py")
    assert reasons("git commit -m a && git push").count("scripts/tool.py: the change adds comments") == 1


def test_git_failing_is_an_error_and_not_an_empty_answer(reasons, monkeypatch, tmp_path):
    monkeypatch.setenv("CLAUDE_PROJECT_DIR", str(tmp_path))
    monkeypatch.setenv("GIT_CEILING_DIRECTORIES", os.path.dirname(tmp_path))
    with pytest.raises(rules.GitFailed):
        reasons("git commit -m a")


def test_an_issue_is_shown_its_rules_once(bash):
    assert [bash("gh issue view 5").get("additionalContext"), bash("gh issue view 5")] == [rules.ISSUE_RULES, {}]
