import os
import shutil
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

SCRIPTS = Path(__file__).resolve().parents[4] / "scripts"


@pytest.fixture()
def unsynced(repository, push, tools):
    push({"src/a.cpp": "int main() {}\n", "src/a.h": "int A();\n"})
    folder = repository / ".claude/scripts"
    shutil.copytree(SCRIPTS, folder, ignore=shutil.ignore_patterns("__pycache__"))

    def run(*arguments):
        done = subprocess.run([sys.executable, str(folder / "local_build.py"), *arguments], capture_output=True, text=True, check=False,
                              env={**os.environ, "DELTAHDL_LOCAL_CXX": "my-clang++", "DELTAHDL_LOCAL_SANITIZERS": "ON"})
        return SimpleNamespace(code=done.returncode, out=done.stdout.splitlines(), err=done.stderr.strip())

    return run


@pytest.fixture()
def local(unsynced):
    unsynced("sync")
    return unsynced


def test_a_build_before_a_sync_fails(unsynced):
    result = unsynced("build", "a")
    assert (result.code, result.err) == (1, "build-local/tree does not exist yet: run sync first")


def test_tests_that_pass_are_reported(local, tools):
    tools.serve(targets={"a": {}, "b": {}})
    result = local("test", "a", "b")
    assert (result.code, result.out[-1]) == (0, "all 2 test targets passed")


def test_a_test_that_fails_fails_the_command(local, tools):
    tools.serve(targets={"a": {}, "b": {"code": 1}})
    result = local("test", "a", "b")
    assert (result.code, result.err) == (1, "1 of 2 test targets failed: b")


def test_a_single_test_shows_what_it_prints(local, tools):
    tools.serve(targets={"a": {"text": "expected 1, got 2", "code": 1}})
    result = local("test", "a")
    assert (result.code, result.out[-1]) == (1, "expected 1, got 2")


def test_the_environment_chooses_the_compiler_and_the_sanitizers(local, tools):
    tools.serve(targets={"a": {}})
    local("build", "a")
    assert {"-DCMAKE_CXX_COMPILER=my-clang++", "-DDELTAHDL_SANITIZERS=ON"} <= set(tools.calls()[0])


def test_a_changed_file_is_linted(local, repository, tools, tmp_path):
    changed = tmp_path / "a.cpp"
    changed.write_text("int main() { return 0; }\n")
    local("sync", "--file", f"src/a.cpp={changed}")
    unit = str(repository / "build-local/tree/src/a.cpp")
    tools.serve(units=[{"directory": "/lint", "file": unit, "command": "clang++"}], tidy={"src.yml": 1})
    result = local("tidy")
    assert (result.code, result.err) == (1, "clang-tidy reported findings under etc/clang_tidy/src.yml")


def test_deltahdl_is_run_with_the_arguments_given(local, tools):
    tools.serve(targets={"deltahdl": {}})
    assert local("run", "a.sv", "--top", "m").out[-2].endswith(" a.sv --top m")
