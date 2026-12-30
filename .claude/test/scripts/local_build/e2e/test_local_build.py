import os
import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace

import pytest

SCRIPTS = Path(__file__).resolve().parents[4] / "scripts"
pytestmark = pytest.mark.usefixtures("tools")


@pytest.fixture(name="unsynced")
def fixture_unsynced(
    repository: Path, push: Callable[[dict[str, str]], str]
) -> Callable[..., SimpleNamespace]:
    push({"src/a.cpp": "int main() {}\n", "src/a.h": "int A();\n"})
    folder = repository / ".claude/scripts"
    shutil.copytree(SCRIPTS, folder, ignore=shutil.ignore_patterns("__pycache__"))

    def run(*arguments: str) -> SimpleNamespace:
        done = subprocess.run(
            [sys.executable, str(folder / "local_build.py"), *arguments],
            capture_output=True,
            text=True,
            check=False,
            env={
                **os.environ,
                "DELTAHDL_LOCAL_CXX": "my-clang++",
                "DELTAHDL_LOCAL_SANITIZERS": "ON",
            },
        )
        return SimpleNamespace(
            code=done.returncode, out=done.stdout.splitlines(), err=done.stderr.strip()
        )

    return run


@pytest.fixture(name="local")
def fixture_local(unsynced: Callable[..., SimpleNamespace]) -> Callable[..., SimpleNamespace]:
    unsynced("sync")
    return unsynced


def test_a_build_before_a_sync_fails(unsynced: Callable[..., SimpleNamespace]) -> None:
    result = unsynced("build", "a")
    assert (result.code, result.err) == (1, "build-local/tree does not exist yet: run sync first")


def test_tests_that_pass_are_reported(
    local: Callable[..., SimpleNamespace], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}, "b": {}})
    result = local("test", "a", "b")
    assert (result.code, result.out[-1]) == (0, "all 2 test targets passed")


def test_a_test_that_fails_fails_the_command(
    local: Callable[..., SimpleNamespace], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}, "b": {"code": 1}})
    result = local("test", "a", "b")
    assert (result.code, result.err) == (1, "1 of 2 test targets failed: b")


def test_a_single_test_shows_what_it_prints(
    local: Callable[..., SimpleNamespace], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {"text": "expected 1, got 2", "code": 1}})
    result = local("test", "a")
    assert (result.code, result.out[-1]) == (1, "expected 1, got 2")


def test_the_environment_chooses_the_compiler_and_the_sanitizers(
    local: Callable[..., SimpleNamespace], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}})
    local("build", "a")
    assert {"-DCMAKE_CXX_COMPILER=my-clang++", "-DDELTAHDL_SANITIZERS=ON"} <= set(tools.calls()[0])


@pytest.fixture(name="without_cmake")
def fixture_without_cmake(
    tmp_path: Path, program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch
) -> None:
    folder = tmp_path / "bare"
    folder.mkdir()
    docker = program(
        "docker",
        f"os.environ['PATH'] = {os.environ['PATH']!r}\n"
        "if sys.argv[1] == 'run':\n"
        "    script = sys.argv[sys.argv.index('python3') + 1:]\n"
        f"    os.execv({sys.executable!r}, [{sys.executable!r}, *script])",
    )
    for path in (docker, docker.with_name("gh"), Path(str(shutil.which("git")))):
        (folder / path.name).symlink_to(path)
    monkeypatch.setenv("PATH", str(folder))


@pytest.mark.usefixtures("without_cmake")
@pytest.mark.parametrize(
    ("code", "expected"), [(0, (0, "")), (1, (1, "1 of 2 test targets failed: b"))]
)
def test_without_cmake_the_tests_are_built_and_run_in_the_container(
    local: Callable[..., SimpleNamespace],
    tools: SimpleNamespace,
    code: int,
    expected: tuple[int, str],
) -> None:
    tools.serve(targets={"a": {}, "b": {"code": code}})
    result = local("test", "a", "b")
    assert (result.code, result.err) == expected


def test_deltahdl_is_run_with_the_arguments_given(
    local: Callable[..., SimpleNamespace], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"deltahdl": {}})
    assert local("run", "--top", "m", "a.sv").out[-2].endswith(" --top m a.sv")
