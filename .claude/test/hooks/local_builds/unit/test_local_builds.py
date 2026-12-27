from pathlib import Path

import pytest

import local_builds

SCRIPT = "python3 .claude/scripts/local_build.py"


def same(text: str) -> str:
    return text


@pytest.mark.parametrize(
    "words",
    [
        ["cmake", "--build", "build-local/out"],
        ["/opt/homebrew/bin/ninja", "-C", "build"],
        ["ctest", "--test-dir", "build"],
        ["make", "-j8"],
        ["clang++", "-c", "src/a.cpp"],
        ["clang-23", "-c", "src/a.c"],
        ["g++", "src/a.cpp"],
        ["c++", "src/a.cpp"],
        ["local_build.py", "run", "a.sv"],
        ["python3", "-u", ".claude/scripts/local_build.py", "run", "a.sv"],
        ["python3", ".claude/scripts/local_build.py", "tidy"],
        ["bash", "-c", "cmake --build build"],
        ["python3", "-c", "import os; os.system('local_build.py test a')"],
    ],
)
def test_a_program_whose_build_is_refused_is_found(words: list[str]) -> None:
    assert local_builds.runs_refused_build(words, same)


@pytest.mark.parametrize(
    "words",
    [
        [],
        ["clang-format", "--style=google", "-i", "src/a.cpp"],
        ["grep", "-n", "cmake", "CMakeLists.txt"],
        ["python3", ".claude/scripts/local_build.py", "sync", "--stage", "d"],
        ["python3", ".claude/scripts/local_build.py", "test", "a", "b"],
        ["python3", "-u", ".claude/scripts/local_build.py", "build", "deltahdl"],
        ["python3", ".claude/scripts/local_build.py"],
        ["local_build.py", "sync"],
        ["local_build.py", "test", "a"],
        ["local_build.py"],
        ["python3", "-m", "pytest", ".claude/test/hooks"],
        ["python3", "-"],
        ["bash"],
        ["bash", "-c"],
        ["bash", "$P/missing.sh"],
        ["python3", "/no/such/script.py"],
    ],
)
def test_a_program_that_builds_nothing_or_only_chosen_targets_is_let_be(words: list[str]) -> None:
    assert not local_builds.runs_refused_build(words, same)


@pytest.mark.parametrize(
    "text",
    [
        "#!/bin/bash\npython3 .claude/scripts/local_build.py test a b\n",
        "cd x\n  exec /usr/bin/ninja -C build\n",
        "subprocess.run(['python3', 'local_build.py', 'build', 'deltahdl'])\n",
        "make all\n",
    ],
)
def test_a_script_that_builds_is_found(tmp_path: Path, text: str) -> None:
    script = tmp_path / "s.sh"
    script.write_text(text)
    assert local_builds.runs_refused_build(["bash", str(script)], same)


@pytest.mark.parametrize(
    "text",
    [
        "#!/bin/bash\npython3 .claude/scripts/local_build.py sync --stage d\n",
        "grep -n cmake CMakeLists.txt\n",
        "print('reflow')\n",
    ],
)
def test_a_script_that_builds_nothing_is_not_found(tmp_path: Path, text: str) -> None:
    script = tmp_path / "s.py"
    script.write_text(text)
    assert not local_builds.runs_refused_build(["python3", str(script)], same)


def test_a_script_named_through_a_variable_is_read(tmp_path: Path) -> None:
    script = tmp_path / "run.sh"
    script.write_text("python3 local_build.py test a\n")
    filled = {"$P/run.sh": str(script)}.get
    assert local_builds.runs_refused_build(["bash", "$P/run.sh"], lambda text: filled(text, text))


@pytest.mark.parametrize(
    ("visible", "programs"),
    [
        ("cmake 'unclosed", None),
        (f"{SCRIPT} test 'unclosed", None),
        (f"x; {SCRIPT} run a.sv", []),
        (f"{SCRIPT} test a; {SCRIPT} tidy", []),
        (f"for name in a b; do {SCRIPT} run $name; done", []),
        ("ninja -C build", [["ninja", "-C", "build"]]),
    ],
)
def test_any_other_local_build_is_refused(visible: str, programs: list[list[str]] | None) -> None:
    filled = None if programs is None else same
    assert local_builds.problems(visible, programs, filled) == [local_builds.ONLY_CHOSEN_TARGETS]


@pytest.mark.parametrize(
    "visible",
    [
        f"{SCRIPT} test a && {SCRIPT} test b",
        "python3 -u local_build.py build a\npython3 -u local_build.py test a",
        f"for name in a b; do {SCRIPT} test $name; done",
        f"for name in a b\ndo\n{SCRIPT} test $name\ndone",
        f"xargs {SCRIPT} test < names",
    ],
)
def test_a_command_may_build_and_test_as_often_as_it_needs(visible: str) -> None:
    assert not local_builds.problems(visible, [], same)


@pytest.mark.parametrize(
    ("visible", "programs"),
    [
        ("grep 'unclosed local_build.py", None),
        ("grep 'local_build.py test' x", [["grep", "local_build.py test", "x"]]),
        ("clang-format -i a.cpp", [["clang-format", "-i", "a.cpp"]]),
        (f"{SCRIPT} sync && {SCRIPT} test a b > log 2>&1", []),
        (f"{SCRIPT} build deltahdl", []),
        ("for name in a b; do cat $name; done", []),
    ],
)
def test_a_command_that_builds_nothing_or_only_chosen_targets_passes(
    visible: str, programs: list[list[str]] | None
) -> None:
    filled = None if programs is None else same
    assert not local_builds.problems(visible, programs, filled)
