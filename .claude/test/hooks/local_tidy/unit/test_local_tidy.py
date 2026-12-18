import pytest

import local_tidy


@pytest.mark.parametrize(
    "words",
    [
        ["clang-tidy", "-p", "build", "src/a.cpp"],
        ["/opt/homebrew/opt/llvm/bin/clang-tidy-23", "src/a.cpp"],
        ["run-clang-tidy", "-p", "build"],
        ["python3", "-u", "/usr/bin/run-clang-tidy.py", "-p", "build"],
        ["brew", "install", "clang-tidy"],
        ["docker", "run", "--rm", "img", "clang-tidy", "src/a.cpp"],
    ],
)
def test_a_program_that_runs_or_installs_clang_tidy_is_found(words: list[str]) -> None:
    assert local_tidy.runs_tidy(words)


@pytest.mark.parametrize(
    "words",
    [
        [],
        ["grep", "-n", "clang-tidy", "x.yml"],
        ["python3", "-u", ".claude/scripts/local_build.py", "test", "a"],
        ["bash"],
        ["brew", "install", "llvm"],
    ],
)
def test_a_program_that_only_names_clang_tidy_is_not_found(words: list[str]) -> None:
    assert not local_tidy.runs_tidy(words)


@pytest.mark.parametrize(
    ("visible", "programs"),
    [
        ("clang-tidy 'unclosed", None),
        ("python3 .claude/scripts/local_build.py tidy", []),
        ("clang-tidy src/a.cpp", [["clang-tidy", "src/a.cpp"]]),
    ],
)
def test_a_local_clang_tidy_run_is_refused(
    visible: str, programs: list[list[str]] | None
) -> None:
    assert local_tidy.problems(visible, programs) == [local_tidy.NO_LOCAL_TIDY]


@pytest.mark.parametrize(
    ("visible", "programs"),
    [
        ("grep 'unclosed etc/clang_tidy/src.yml", None),
        ("grep -n clang-tidy x.yml", [["grep", "-n", "clang-tidy", "x.yml"]]),
    ],
)
def test_a_command_that_runs_no_clang_tidy_passes(
    visible: str, programs: list[list[str]] | None
) -> None:
    assert not local_tidy.problems(visible, programs)
