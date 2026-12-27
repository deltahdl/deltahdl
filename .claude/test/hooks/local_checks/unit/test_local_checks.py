import pytest

import local_checks


@pytest.mark.parametrize(
    "words",
    [
        ["clang-tidy", "-p", "build", "src/a.cpp"],
        ["/opt/homebrew/opt/llvm/bin/clang-tidy-23", "src/a.cpp"],
        ["run-clang-tidy", "-p", "build"],
        ["python3", "-u", "/usr/bin/run-clang-tidy.py", "-p", "build"],
        ["brew", "install", "clang-tidy"],
        ["docker", "run", "--rm", "img", "clang-tidy", "src/a.cpp"],
        ["assert-cpp-definition-is-used", "src"],
        ["/Users/a/.local/bin/assert-cpp-definition-is-used", "src"],
        ["python3", "-m", "assert_cpp_definition_is_used", "src"],
        ["pip", "install", "assert-cpp-definition-is-used"],
        ["pipx", "install", "assert_cpp_definition_is_used"],
        ["python3", "-m", "assert_tests_are_in_their_tier", "unit", "test/src/unit/a.cpp"],
        ["python3", "-m", "assert_tests_are_in_their_tier.pytest_with_case_markers", "a.py"],
        ["python3", "scripts/assert_tests_are_in_their_tier/__main__.py", "filter"],
        ["docker", "run", "img", "python3", "-m", "assert_tests_are_in_their_tier", "e2e"],
    ],
)
def test_a_program_that_runs_or_installs_a_check_left_to_ci_is_found(words: list[str]) -> None:
    assert local_checks.runs_check(words)


@pytest.mark.parametrize(
    "words",
    [
        [],
        ["grep", "-n", "clang-tidy", "x.yml"],
        ["grep", "-n", "assert-cpp-definition-is-used", "x.yml"],
        ["ls", "scripts/assert_tests_are_in_their_tier"],
        ["python3", "-u", ".claude/scripts/local_build.py", "test", "a"],
        ["bash"],
        ["brew", "install", "llvm"],
        ["pip", "install", "assert-no-comments"],
        ["assert-no-comments", "src"],
    ],
)
def test_a_program_that_only_names_a_check_is_not_found(words: list[str]) -> None:
    assert not local_checks.runs_check(words)


@pytest.mark.parametrize(
    ("visible", "programs"),
    [
        ("clang-tidy 'unclosed", None),
        ("assert-cpp-definition-is-used 'unclosed", None),
        ("python3 -m assert_tests_are_in_their_tier unit 'unclosed", None),
        ("clang-tidy src/a.cpp", [["clang-tidy", "src/a.cpp"]]),
        ("assert-cpp-definition-is-used src", [["assert-cpp-definition-is-used", "src"]]),
    ],
)
def test_a_local_run_of_a_check_left_to_ci_is_refused(
    visible: str, programs: list[list[str]] | None
) -> None:
    assert local_checks.problems(visible, programs) == [local_checks.NO_LOCAL_CHECKS]


@pytest.mark.parametrize(
    ("visible", "programs"),
    [
        ("grep 'unclosed etc/clang_tidy/src.yml", None),
        ("grep 'assert-cpp-definition-is-used-in-src x.log", None),
        ("ls 'scripts/assert_tests_are_in_their_tier", None),
        ("grep -n clang-tidy x.yml", [["grep", "-n", "clang-tidy", "x.yml"]]),
    ],
)
def test_a_command_that_runs_no_such_check_passes(
    visible: str, programs: list[list[str]] | None
) -> None:
    assert not local_checks.problems(visible, programs)
