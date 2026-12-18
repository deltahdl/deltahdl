from pathlib import Path

import pytest

import guard_bash
import local_builds
import local_tidy
import rules

ROOT = Path("/repository")
SHA = "0123456789abcdef0123456789abcdef01234567"


@pytest.mark.parametrize(
    "message",
    [
        "Say what changed",
        "Say what changed\n\nRefs #12\n",
        "Say what changed\n\nRefs #12\nRefs #13\n",
        "Use &#35 in HTML",
    ],
)
def test_a_message_that_names_its_issues_on_refs_lines_passes(message: str) -> None:
    assert not guard_bash.message_problems("It", message)


@pytest.mark.parametrize(("message", "expected"), [
    ("Fixes #12\n\nRefs #12", "closes issue #12 by keyword"),
    ("closed: owner/name#12\n\nRefs #12", "closes issue #12 by keyword"),
    ("Change it\n\nRefs #12, #13", "is not of the form 'Refs #N'"),
    ("Change it for #12", "has no line 'Refs #N'"),
])
def test_a_message_that_closes_or_hides_an_issue_is_reported(message: str, expected: str) -> None:
    assert expected in "\n".join(guard_bash.message_problems("It", message))


@pytest.mark.parametrize(("command", "expected"), [
    ("git commit -F - <<'EOF'\nA title\n\nA body\nEOF", "A title\n\nA body"),
    ("git commit -m 'A title' -m \"A \\\"body\\\" \\\\\"", 'A title\n\nA "body" \\'),
    ("git commit --amend", None),
    ("git status", None),
    ("git commit -F /no/such/file", None),
])
def test_the_commit_message_is_read_from_the_command(command: str, expected: str | None) -> None:
    assert (
        guard_bash.commit_message(command, guard_bash.outside_heredocs(command), ROOT) == expected
    )


def test_heredoc_bodies_are_blanked_and_every_other_line_kept() -> None:
    assert (
        guard_bash.outside_heredocs("cat <<A\nrm\nA\nls\ncat <<B\nrm")
        == "cat <<A\n  \nA\nls\ncat <<B\n  "
    )


@pytest.mark.parametrize(
    "command",
    [
        "python3 .claude/scripts/local_build.py test a b",
        "python3 local_build.py build deltahdl",
        "python3 .claude/scripts/local_build.py run a.sv",
        "cmake --build build-local/out --target deltahdl",
        "ninja -C build-local/out",
        "env CC=clang clang++ -c src/a.cpp",
        "echo $(ninja --version)",
        "P=/tmp/s; bash $P/build.sh",
        "cmake 'unclosed",
    ],
)
def test_a_local_build_is_refused(command: str, tmp_path: Path) -> None:
    (tmp_path / "build.sh").write_text("python3 local_build.py test a\n")
    command = command.replace("/tmp/s", str(tmp_path))
    assert guard_bash.build_problems(command) == [local_builds.NO_LOCAL_BUILD]


@pytest.mark.parametrize(
    "command",
    [
        "grep 'local_build.py test' x",
        "python3 .claude/scripts/local_build.py sync --stage d",
        "cat <<EOF\nlocal_build.py test a\ncmake --build b\nEOF",
        "clang-format --style=google -i src/a.cpp",
        "gh run view 1 --log | grep ninja",
        "ls",
    ],
)
def test_a_command_that_builds_nothing_passes(command: str) -> None:
    assert not guard_bash.build_problems(command)


@pytest.mark.parametrize(
    "command",
    [
        "python3 .claude/scripts/local_build.py tidy --since origin/main",
        "cd x && local_build.py tidy src/a.cpp",
        "clang-tidy -p build src/a.cpp",
        "/opt/homebrew/opt/llvm/bin/clang-tidy src/a.cpp",
        "run-clang-tidy -p build",
        "env FOO=1 clang-tidy-23 src/a.cpp",
        "echo $(clang-tidy --version)",
        "python3 /usr/bin/run-clang-tidy.py -p build",
        "docker run --rm img clang-tidy src/a.cpp",
        "brew install clang-tidy",
        "pip install clang-tidy",
        "cmake --build build --target clang-tidy",
        "clang-tidy 'unclosed",
    ],
)
def test_a_local_clang_tidy_run_is_refused(command: str) -> None:
    assert guard_bash.tidy_problems(command) == [local_tidy.NO_LOCAL_TIDY]


@pytest.mark.parametrize(
    "command",
    [
        "grep -n clang-tidy .github/workflows/deltahdl.yml",
        "cat etc/clang_tidy/src.yml",
        "python3 .claude/scripts/local_build.py sync --stage d",
        "cat <<EOF\nclang-tidy src/a.cpp\nEOF",
        "gh run view 1 --log | grep 'lint-src-with-clang-tidy'",
        "grep 'unclosed etc/clang_tidy/src.yml",
    ],
)
def test_a_command_that_only_names_clang_tidy_passes(command: str) -> None:
    assert not guard_bash.tidy_problems(command)


@pytest.mark.parametrize(
    "command",
    [
        "git show 0123456",
        f"gh run list --commit {SHA}",
        'gh run list --commit "$(git rev-parse HEAD)"',
        "gh issue list",
    ],
)
def test_a_full_sha_or_none_passes(command: str) -> None:
    assert not guard_bash.short_sha_problems(command)


@pytest.mark.parametrize(
    "command",
    [
        "gh run list --commit 0123456",
        "gh run list -c 0123456",
        "curl https://api.github.com/x?head_sha=0123456",
    ],
)
def test_a_short_sha_is_reported(command: str) -> None:
    assert "'0123456' is a short SHA" in guard_bash.short_sha_problems(command)[0]


@pytest.mark.parametrize(
    ("path", "lines", "reported"),
    [
        ("src/a.cpp", 1000, False),
        ("src/a.cpp", 1001, True),
        ("lib/cpp/a.h", 1001, True),
        ("src/a.txt", 1001, False),
        ("scripts/a.cpp", 1001, False),
        ("src/simulator/vpi_user.h", 1001, False),
    ],
)
def test_a_long_c_file_is_reported(path: str, lines: int, reported: bool) -> None:
    assert bool(guard_bash.size_problems(path, "\n" * lines)) is reported


@pytest.mark.parametrize(("path", "content", "added", "expected"), [
    ("src/a.cpp", "int a;\n// why\n", {2}, "adds comments on line(s) 2;"),
    ("scripts/a.py", "a = (\n", {1}, "cannot be read for comments"),
    ("src/a.cpp", "int a;\n// why\n", {1}, ""),
    ("src/simulator/vpi_user.h", "// why\n", {1}, ""),
    ("test/src/e2e/source_text_comments_only.sv", "// why\n", {1}, ""),
    ("README.md", "// why\n", {1}, ""),
    ("CMakeLists.txt", "# why\n", {1}, "adds comments on line(s) 1;"),
])
def test_an_added_comment_is_reported(
    path: str, content: str, added: set[int], expected: str
) -> None:
    assert expected in "".join(guard_bash.comment_problems(path, content, added))


@pytest.mark.parametrize(("path", "content", "added", "reported"), [
    ("src/a.cpp", "// why\n", {1}, True), ("README.md", "// why\n", {1}, False),
])
def test_only_a_watched_file_is_read_for_comments(
    path: str, content: str, added: set[int], reported: bool
) -> None:
    assert bool(guard_bash.comment_problems(path, content, added)) is reported


@pytest.mark.parametrize(("diff", "expected"), [
    ("", set()), ("@@ -1,2 +3,2 @@\n", {3, 4}), ("@@ -1 +3 @@\n@@ -9,0 +12,0 @@\n", {3}),
])
def test_the_added_lines_are_read_from_a_diff(diff: str, expected: set[int]) -> None:
    assert guard_bash.parse_added(diff) == expected


@pytest.mark.parametrize(("path", "diff", "expected"), [
    ("test/a.cpp", "-TEST(A, B) {\n", "test/a.cpp loses test(s) A.B"),
    ("test/a.cpp", "+TEST(A, DISABLED_B) {\n", "test/a.cpp adds DISABLED_B"),
])
def test_a_lost_or_disabled_test_is_noted(path: str, diff: str, expected: str) -> None:
    assert guard_bash.test_notes(path, diff)[0].startswith(expected)


@pytest.mark.parametrize(
    ("path", "diff"),
    [
        ("test/a.cpp", "-TEST(A, B) {\n+TEST(A, B) {\n"),
        ("test/a.cpp", ""),
        ("src/a.cpp", "-TEST(A, B) {\n"),
    ],
)
def test_a_test_that_moved_or_a_file_of_no_tests_needs_no_note(path: str, diff: str) -> None:
    assert not guard_bash.test_notes(path, diff)


@pytest.mark.parametrize(("command", "expected"), [
    ("gh issue close 5", [rules.CLOSE_RULES]),
    ("gh issue view 5", [rules.ISSUE_RULES]),
    ("gh issue view --help", []),
    ("gh issue edit 5; gh issue comment 5", [rules.ISSUE_RULES, rules.LRM_RULES]),
    ("gh run list", []),
])
def test_an_issue_command_shows_its_rules(command: str, expected: list[str]) -> None:
    assert guard_bash.issue_blocks({}, command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("sed -i s/a/b/ src/a.cpp", [rules.SRC_RULES]),
    ("echo x > test/src/unit/a.cpp", [rules.TEST_RULES]),
    ("cp a src/a.cpp; cp a src/b.cpp", [rules.SRC_RULES]),
    ("cat src/a.cpp", []),
])
def test_a_write_to_a_source_file_shows_its_rules(command: str, expected: list[str]) -> None:
    assert guard_bash.touch_blocks({}, command) == expected
