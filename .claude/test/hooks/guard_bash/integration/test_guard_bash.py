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
FORMS = (
    "git {}",
    "A=1 git {}",
    "env A=1 git {}",
    "env --unset A git {}",
    "time git {}",
    "{{ git {}; }}",
    "if git {}; then ls; fi",
    "while ! git {}; do ls; done",
    "f() {{ git {}; }}; f",
    "git --no-pager {}",
    "/usr/bin/git {}",
    "G=git; $G {}",
    "bash -c 'git {}'",
    "bash <<'EOF'\ngit {}\nEOF",
    "cat <<'EOF' | sh\ngit {}\nEOF",
    "echo 'git {}' | sh",
    "eval git {}",
    "eval 'git {}'",
)
HANDED = (
    "ls | xargs git {}",
    "find . -exec git {} \\;",
    "ls | xargs sh -c 'git {}'",
    "$G {}",
    "$X git {}",
    "G='git -C .'; $G {}",
    "g() {{ git \"$@\"; }}; g {}",
    "$SHELL -c 'git {}'",
    "su me -c 'git {}'",
    "python3 -c '; git {}'",
    "python3 -c 'import os; os.system(\"git {}\")'",
)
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


def test_the_first_commit_is_shown_the_rules_for_commits(
    bash: Callable[..., dict[str, Any]], repository: Path, git: Callable[..., str]
) -> None:
    (repository / "README.md").write_text("Changed.\n")
    git(repository, "add", "README.md")
    told = [bash("git commit -m 'Change it'").get("additionalContext") for _ in range(2)]
    assert told == [rules.COMMIT_RULES, None]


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
    ("git add -p README.md && git commit -m a", False),
    ("git add -Av && git commit -m a", True),
    ("git stage src && git commit -m a", True),
    ("git add 'src/*.cpp' && git commit -m a", True),
    (f"F={MAIN}; git add $F && git commit -m a", True),
    ("cd src && git add main.cpp && git commit -m a", True),
    ("git -C src add main.cpp && git commit -m a", True),
    ("git commit -a -m a", True),
    ("git commit -am a", True),
    ("git commit --all -m a", True),
    ("git commit -p -m a", True),
    ("git commit --interactive -m a", True),
    (f"git commit -m a {MAIN}", True),
    (f"git commit {MAIN} -m a", True),
    (f"git commit -m a -- {MAIN}", True),
    (f"git commit -m a -i {MAIN}", True),
    (f"git commit --include {MAIN} -m a", True),
    (f"git commit -o {MAIN} -m a", True),
    (f"git commit -m a --only {MAIN}", True),
    ("git commit -m a src", True),
    ("git commit -m a .", True),
    ("git commit -m a 'src/*.cpp'", True),
    (f"F={MAIN}; git commit -m a $F", True),
    ("cd src && git commit -m a main.cpp", True),
    ("git -C src commit -m a main.cpp", True),
    ("git commit -m a README.md", False),
    (f"git commit -m {MAIN}", False),
    (f"git commit -F {MAIN}", False),
    (f"git commit -C {MAIN}", False),
    (f"git commit --author {MAIN} -m a", False),
    ("git commit -m a", False),
    ("git --version && git commit -m a", False),
])
def test_a_commit_is_checked_with_the_files_it_takes_in_as_it_runs(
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


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("rm --quiet src/spare.cpp", "no clause is declared for the change"),
        ("mv src/spare.cpp spare.cpp", "no clause is declared for the change"),
        ("rm --quiet README.md", ""),
        ("mv README.md read.md", ""),
    ],
)
def test_a_commit_that_takes_a_source_file_away_changes_deltahdl(
    reasons: Callable[..., str],
    repository: Path,
    git: Callable[..., str],
    command: str,
    expected: str,
) -> None:
    git(repository, *command.split())
    said = reasons("git commit -m 'Drop it'")
    assert (expected in said, bool(said)) == (True, bool(expected))


@pytest.fixture(name="amend")
def fixture_amend(
    committed: Callable[[str, str, str], None], reasons: Callable[..., str]
) -> Callable[..., str]:
    def run(message: str, arguments: str, name: str = MAIN) -> str:
        committed(name, "int main() { return 1; }\n", message)
        return reasons(f"git commit --amend {arguments}")

    return run


@pytest.mark.parametrize(
    ("message", "arguments", "expected"),
    [
        (CITED, "", ""),
        (CITED, "--no-edit", ""),
        (CITED, "-m 'Change it'", "does not cite the declared §6.18"),
        (CITED, f"-m '{CITED}Under §99.9 too.'", "§99.9"),
        ("Change it", "", "does not cite the declared §6.18"),
        ("Change it", "--no-edit", "does not cite the declared §6.18"),
        ("Change it", f"-m '{CITED}'", ""),
    ],
)
def test_an_amended_commit_of_deltahdl_is_judged_by_its_message(
    amend: Callable[..., str],
    declare: Callable[..., dict[str, Any]],
    message: str,
    arguments: str,
    expected: str,
) -> None:
    declare("6.18")
    said = amend(message, arguments)
    assert (expected in said, bool(said)) == (True, bool(expected))


@pytest.mark.parametrize(
    ("name", "expected"), [(MAIN, "no clause is declared for the change"), ("README.md", "")]
)
def test_an_amended_commit_needs_a_clause_when_the_one_it_replaces_changed_deltahdl(
    amend: Callable[..., str], name: str, expected: str
) -> None:
    said = amend(CITED, "--no-edit", name)
    assert (expected in said, bool(said)) == (True, bool(expected))


def test_an_amended_commit_declared_mechanical_is_held_to_it_whole(
    amend: Callable[..., str], declare: Callable[..., dict[str, Any]]
) -> None:
    declare(reason="format it")
    assert f"{MAIN}:1: changes 0 into 1" in amend("Format it\n\nNo clause: format it", "")


def test_a_source_file_is_deleted_under_a_declared_clause(
    commit: Callable[..., str], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18")
    assert commit({"src/spare.cpp": None}, CITED) == ""


@pytest.mark.parametrize(
    ("command", "refused"),
    [
        ("git rm README.md; git commit -m a", True),
        ("git commit -m a; git rm README.md", False),
        ("for i in 1 2; do git commit -m a; git rm README.md; done", True),
        ("while ls; do git commit -m a; git rm README.md; done", True),
        ("bash -c 'until ls; do git commit -m a; git rm README.md; done'", True),
        ("f() { git commit -m a; }; git rm README.md; f", True),
        ("function f { git commit -m a; }; git rm README.md; f", True),
        ("f () { git commit -m a; }; git rm README.md; f", True),
        ("bash <<'EOF'\nfor i in 1 2; do git commit -m a; git rm README.md; done\nEOF", True),
        ("git commit -m 'for a'; cat > a <<'EOF'\nfor i in 1; do ls; done\nEOF\ngit rm b", False),
        ("for i in 1 2; do bash -c 'git commit -m a; git rm README.md'; done", True),
        ("f() { bash -c 'git commit -m a'; }; git rm README.md; f", True),
        ("bash -c 'git commit -m a; git rm README.md'; for i in 1 2; do ls; done", False),
        ("for i in 1 2; do git commit -m a; git status; done", False),
    ],
)
def test_a_commit_is_refused_when_another_git_command_may_stage_for_it(
    reasons: Callable[..., str], command: str, refused: bool
) -> None:
    assert ("what git rm leaves staged" in reasons(command)) is refused


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git cherry-pick main", "git cherry-pick would make a commit unjudged"),
        ("git cherry-pick --no-commit main", ""),
        ("bash -c 'git merge main'", "git merge would make a commit unjudged"),
        ("git rebase --exec 'git revert HEAD' main", "git revert would make a commit unjudged"),
        ("git rebase --exec 'git commit --amend' main", "what git rebase leaves staged"),
        ("git rebase main", ""),
    ],
)
def test_a_commit_that_git_commit_does_not_make_is_refused(
    reasons: Callable[..., str], command: str, expected: str
) -> None:
    said = reasons(command)
    assert (expected in said, bool(said)) == (True, bool(expected))


def test_a_commit_is_checked_from_the_folder_claude_code_names(
    reasons: Callable[..., str], repository: Path
) -> None:
    (repository / MAIN).write_text("int main()   { return 0; }\n")
    assert f"{MAIN} is not formatted" in reasons(
        "git commit -m a main.cpp", cwd=str(repository / "src")
    )


def test_a_file_the_command_changes_before_its_commit_takes_it_in_is_checked(
    reasons: Callable[..., str], declare: Callable[..., dict[str, Any]]
) -> None:
    declare("6.18")
    assert "does not cite the declared §6.18" in reasons(
        f"sed -i '' s/0/1/ {MAIN} && git commit -am a"
    )


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git commit -m a $F", "which files ${F} names in git commit"),
        ('git commit -m a -- "$F"', "which files ${F} names in git commit"),
        ("git add $F && git commit -m a", "which files ${F} names in git add"),
        ("git add $(ls) && git commit -m a", "which files $() names in git add"),
        ("cd $D && git commit -m a main.cpp", "which folder git commit runs in"),
        ("ls | xargs git add && git commit -m a", "which files xargs names in git add"),
        ("$G commit -m a", "which files ${G} names in git commit"),
        ("git $C -m a", "what git ${C} does"),
        ("su me -c 'git commit -m a'", "which files the text that names git commit stages"),
        ("git commit -m a --pathspec-from-file=names", "which files git commit --pathspec-from-"),
        ("git add 'a && git commit -m 'b c'", "where the words of this command end, as a single"),
    ],
)
def test_a_commit_whose_files_the_hook_cannot_tell_is_refused(
    reasons: Callable[..., str], command: str, expected: str
) -> None:
    assert reasons(command).startswith(f"The hook cannot tell {expected}")


def test_an_add_without_a_commit_may_name_its_files_in_any_way(reasons: Callable[..., str]) -> None:
    assert reasons("git add $F") == ""


@pytest.mark.parametrize(
    ("message", "expected"),
    [("Change it as §6.18 has it", ""), ("Change it", "does not cite the declared §6.18")],
)
def test_a_commit_of_every_change_is_held_to_its_message(
    reasons: Callable[..., str], repository: Path, declare: Callable[..., dict[str, Any]],
    message: str, expected: str,
) -> None:
    declare("6.18")
    (repository / MAIN).write_text("int main() { return 1; }\n")
    said = reasons(f"git commit -am '{message}'")
    assert (expected in said, bool(said)) == (True, bool(expected))


def test_every_commit_of_a_command_has_its_message_checked(commit: Callable[..., str]) -> None:
    command = "git commit -m 'Change it' && git commit --allow-empty -F - <<'EOF'\n{}\nEOF"
    said = commit({"README.md": "Changed.\n"}, "Fixes #12", command)
    assert "closes issue #12 by keyword" in said


@pytest.fixture(name="noted")
def fixture_noted(
    bash: Callable[..., dict[str, Any]],
    repository: Path,
    git: Callable[..., str],
    declare: Callable[..., dict[str, Any]],
) -> Callable[..., str]:
    def run(*staging: str) -> str:
        declare("6.18")
        git(repository, *staging)
        return str(bash(f"git commit -F - <<'EOF'\n{CITED}EOF")["additionalContext"])

    return run


@pytest.mark.parametrize(
    ("command", "refused"),
    [
        ("git commit -F message.txt", True),
        ("S=.; git commit -F $S/message.txt", True),
        ("git commit -F - < message.txt", True),
        ("echo 'Change it' > message.txt && git commit -F message.txt", False),
        ("git commit -m 'Change it' --trailer 'Fixes=#12'", True),
        ("git commit -m 'Change it' --trailer 'Note=#12'", False),
    ],
)
def test_a_commit_is_judged_by_the_message_it_will_have(
    repository: Path, reasons: Callable[..., str], command: str, refused: bool
) -> None:
    (repository / "message.txt").write_text("Fixes #12\n")
    assert ("closes issue #12 by keyword" in reasons(command)) is refused


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git commit -F message.txt", ""),
        ("S=.; git commit -F $S/message.txt", ""),
        ("echo x > message.txt; git commit -F message.txt", "its message could not be read"),
        ("git commit -F $S/message.txt", "its message could not be read"),
    ],
)
def test_a_commit_of_deltahdl_needs_a_message_the_hook_can_read(
    commit: Callable[..., str],
    declare: Callable[..., dict[str, Any]],
    command: str,
    expected: str,
) -> None:
    declare("6.18")
    said = commit({"message.txt": CITED, MAIN: "int main() { return 1; }\n"}, "", command)
    assert (expected in said, bool(said)) == (True, bool(expected))


def test_a_lost_test_is_noted_beside_the_commit_rules(
    noted: Callable[..., str], repository: Path
) -> None:
    (repository / UNIT).write_text("TEST(Main, DISABLED_Other) { EXPECT_EQ(1, 1); }\n")
    assert "loses test(s) Main.Returns" in noted("add", UNIT)


@pytest.mark.parametrize(
    ("staging", "lost"),
    [
        (("rm", "--quiet", UNIT), True),
        (("mv", UNIT, "main.txt"), True),
        (("mv", UNIT, "test/src/unit/test_first.cpp"), False),
    ],
)
def test_a_deleted_file_loses_its_tests_unless_another_file_gains_them(
    noted: Callable[..., str], staging: tuple[str, ...], lost: bool
) -> None:
    assert ("loses test(s) Main.Returns" in noted(*staging)) is lost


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


@pytest.mark.parametrize(
    "command",
    [
        f"git add {MAIN} && git commit -m 'No clause: format it'",
        "git commit -am 'No clause: format it'",
        f"git commit -m 'No clause: format it' {MAIN}",
    ],
)
def test_a_mechanical_commit_is_staged_first(
    reasons: Callable[..., str], repository: Path, declare: Callable[..., dict[str, Any]],
    command: str,
) -> None:
    declare(reason="format it")
    (repository / MAIN).write_text("#include <vector>\nint main() { return 0; }\n")
    assert f"The commit adds {MAIN} as it runs" in reasons(command)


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


@pytest.mark.parametrize("name", ["scripts/tool.py", "scripts/na\u00efve.py", 'scripts/a"b.py'])
def test_a_push_checks_every_commit_it_carries(
    committed: Callable[[str, str, str], None], reasons: Callable[..., str], name: str
) -> None:
    committed(name, "VALUE = 2  # why\n", "Fixes #12")
    assert [
        part in reasons("git push")
        for part in ("closes issue #12 by keyword", f"{name}: the change adds comments")
    ] == [True, True]


def test_a_pushed_file_whose_name_reads_as_a_pattern_is_not_taken_for_another(
    committed: Callable[[str, str, str], None], reasons: Callable[..., str], repository: Path,
    git: Callable[..., str],
) -> None:
    committed("scripts/a[1].py", "VALUE = 1  # old\n", "Start it")
    git(repository, "push", "--quiet", "origin", "main")
    committed("scripts/a[1].py", "VALUE = 1  # old\nMORE = 2\n", "Say more")
    committed("scripts/a1.py", "VALUE = 3\n", "Say more")
    assert reasons("git push") == ""


@pytest.mark.parametrize("form", FORMS)
def test_a_commit_is_checked_wherever_it_stands_in_a_command(
    reasons: Callable[..., str], repository: Path, git: Callable[..., str], form: str
) -> None:
    (repository / MAIN).write_text("int main() { return 1; }\n")
    git(repository, "add", MAIN)
    assert "no clause is declared for the change" in reasons(form.format("commit -m a"))


@pytest.mark.parametrize("form", HANDED)
def test_a_commit_the_hook_cannot_follow_is_refused(reasons: Callable[..., str], form: str) -> None:
    assert "The hook cannot tell wh" in reasons(form.format("commit -m a"))


@pytest.mark.parametrize("form", [*FORMS, *HANDED])
def test_a_push_is_checked_wherever_it_stands_in_a_command(
    committed: Callable[[str, str, str], None], reasons: Callable[..., str], form: str
) -> None:
    committed("README.md", "Changed.\n", "Fixes #12")
    assert "closes issue #12 by keyword" in reasons(form.format("push"))


@pytest.mark.parametrize(
    "command",
    [
        "grep -n 'a\\|git commit' README.md",
        "LC_ALL=C /usr/bin/grep 'a\\|git push' README.md",
        "echo 'done; git commit -m a'",
        "git log --grep='a; git push'",
        "gh issue close 5 --comment 'It ran `git commit`'",
        "for word in git commit; do ls; done",
        "bash scripts/tool.sh",
    ],
)
def test_a_text_that_only_names_a_commit_or_a_push_is_neither(
    committed: Callable[[str, str, str], None],
    reasons: Callable[..., str],
    repository: Path,
    git: Callable[..., str],
    command: str,
) -> None:
    committed("README.md", "Changed.\n", "Fixes #12")
    (repository / MAIN).write_text("int main() { return 1; }\n")
    git(repository, "add", MAIN)
    assert reasons(command) == ""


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
) -> Callable[..., str]:
    def leave(
        *names: str,
        message: str = "Change it",
        path: str = "src/spare.cpp",
        said: str = "it failed",
    ) -> str:
        sha = git(repository, "rev-parse", "origin/main").strip()
        failures = [{"name": name, "said": said, "charged": sha} for name in names]
        (repository / ".git/judge_run.json").write_text(
            json.dumps({"sha": sha, "failures": [], "gaps": [], "stops": failures})
        )
        committed(path, "static int Spare() { return 2; }\n", message)
        return sha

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
    verdict: Callable[..., str], reasons: Callable[..., str], message: str, left: list[str]
) -> None:
    charged = verdict("Suite.Case", "delta::Box::Area", message=message)
    assert [line for line in reasons("git push").splitlines() if line.startswith("  ")] == [
        f"  {name}: it failed (charged to {charged})" for name in left
    ]


@pytest.mark.parametrize("said", ["it failed", "assert-coverage-unit-tests: line 3"])
def test_a_commit_to_deltahdl_names_no_failure_whatever_the_verdict_lists(
    verdict: Callable[..., None],
    declare: Callable[..., dict[str, Any]],
    commit: Callable[..., str],
    said: str,
) -> None:
    verdict("Suite.Case", said=said)
    declare("6.18")
    assert commit({MAIN: "int main() { return 1; }\n"}, "Change it as §6.18 has it") == ""


@pytest.fixture(name="skipping")
def fixture_skipping(
    repository: Path,
    scratch: Path,
    committed: Callable[[str, str, str], None],
    git: Callable[..., str],
) -> Callable[[str], None]:
    def leave(label: str) -> None:
        stop = {"name": "Area", "said": "a", "charged": "b", "waits": {"#5": ["needs decision"]}}
        sha = git(repository, "rev-parse", "origin/main").strip()
        (repository / ".git/judge_run.json").write_text(json.dumps({"sha": sha, "stops": [stop]}))
        (scratch / "autopilot.json").write_text(json.dumps({"skip_labels": [label]}))
        committed("src/spare.cpp", "static int Spare() { return 2; }\n", "Change it")

    return leave


@pytest.mark.parametrize("label", ["needs decision", "later"])
def test_a_failure_waiting_on_an_issue_autopilot_skips_holds_no_push(
    skipping: Callable[[str], None], reasons: Callable[..., str], label: str
) -> None:
    skipping(label)
    assert ("names none of" in reasons("git push")) is (label == "later")


@pytest.mark.parametrize(
    ("said", "expected"),
    [("assert-coverage-unit-tests: line 3", (False, True)), ("it failed", (False, False))],
)
def test_a_push_with_few_gaps_goes_through_and_says_how_many(
    verdict: Callable[..., None], bash: Callable[..., dict[str, Any]], said: str,
    expected: tuple[bool, bool],
) -> None:
    verdict("Area", "Edge", message="Test Area", said=said)
    answer = bash("git push")
    told = "names 1 of the 2 coverage gaps" in answer.get("additionalContext", "")
    assert ("permissionDecision" in answer, told) == expected


def test_a_batch_is_not_written_by_a_command_before_the_last_push_is_judged(
    unjudged: str, declare: Callable[..., dict[str, Any]], reasons: Callable[..., str]
) -> None:
    declare("6.18")
    assert f"judge_run.py {unjudged} first" in reasons(f"rm {MAIN}")


def test_a_push_that_is_not_judged_holds_no_commit(
    unjudged: str, commit: Callable[..., str]
) -> None:
    told = commit({MAIN: "int main() { return 1; }\n"}, "Test Area")
    assert f"judge_run.py {unjudged} first" not in told


@pytest.mark.usefixtures("ci_runs")
def test_nothing_is_refused_for_a_run_that_is_watched(
    verdict: Callable[..., None],
    declare: Callable[..., dict[str, Any]],
    commit: Callable[..., str],
    reasons: Callable[..., str],
) -> None:
    verdict("Suite.Case", message="Mend Suite.Case")
    declare("6.18")
    asked = (f"rm {MAIN}", "sed -n 1p README.md", "bash x.sh", "git push")
    told = [reasons(command) for command in asked]
    told.append(commit({MAIN: "int main() { return 1; }\n"}, "Change it as §6.18 has it"))
    assert told == [""] * 5


def test_a_commit_pushed_by_its_own_command_names_the_failures_it_mends(
    verdict: Callable[..., None], commit: Callable[..., str]
) -> None:
    verdict("Suite.Case", message="Mend Suite.Case")
    command = "git commit -F - <<'EOF' && git push origin main\n{}\nEOF"
    assert commit({"README.md": "Mended.\n"}, "Mend Suite.Case", command) == ""


def test_after_a_red_verdict_a_push_that_leaves_deltahdl_alone_goes_through(
    verdict: Callable[..., None], reasons: Callable[..., str]
) -> None:
    verdict("Suite.Case", path="README.md")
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


def test_the_first_issue_command_is_shown_every_rule_for_issues(
    bash: Callable[..., dict[str, Any]],
) -> None:
    shown = "\n\n".join([rules.ISSUE_RULES, rules.CLOSE_RULES, rules.LRM_RULES])
    told = [
        bash(command).get("additionalContext")
        for command in ("gh issue view 5", "gh issue view 6", "gh issue close 5")
    ]
    assert told == [shown, None, None]


@pytest.mark.parametrize(
    ("command", "shown"),
    [
        ("new() { gh issue create --title a; }; new", True),
        ("GH_PAGER=cat gh issue view 5", True),
        ("env A=1 gh issue view 5", True),
        ("if gh issue view 5; then ls; fi", True),
        ("gh -R a/b issue view 5", True),
        ("gh --repo=a/b issue view 5", True),
        ("/opt/homebrew/bin/gh issue view 5", True),
        ("gh issue list", False),
        ("gh pr view 5", False),
        ("grep 'a\\|gh issue view' README.md", False),
    ],
)
def test_an_issue_command_is_known_wherever_it_stands_in_a_command(
    bash: Callable[..., dict[str, Any]], command: str, shown: bool
) -> None:
    assert (rules.ISSUE_RULES in bash(command).get("additionalContext", "")) is shown
