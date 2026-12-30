import json
import os
import runpy
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

SCRIPTS = Path(__file__).resolve().parents[2] / "scripts"
sys.path.insert(0, str(SCRIPTS))

TOOL = """
from pathlib import Path

world = json.loads(Path(os.environ["TOOLS_WORLD"]).read_text())
words = [Path(sys.argv[0]).name, *sys.argv[1:]]
with open(os.environ["TOOLS_LOG"], "a") as log:
    log.write(json.dumps(words) + "\\n")


def after(name):
    return words[words.index(name) + 1]


def configure():
    folder = Path(after("-B"))
    folder.mkdir(parents=True, exist_ok=True)
    if "-G" in words:
        compiler = next(word.split("=", 1)[1] for word in words if \
word.startswith("-DCMAKE_CXX_COMPILER="))
        (folder / "CMakeCache.txt").write_text(f"# \
made\\nCMAKE_CXX_COMPILER:PATH={compiler}\\nCMAKE_GENERATOR:INTERNAL={after('-G')}\\n")


def build():
    for target in words[words.index("--target") + 1:]:
        if target not in world["targets"]:
            sys.exit(f"unknown target {target}")
        for place in world["targets"][target].get("at", ["test"]):
            path = Path(after("--build"), place, target)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"#!{sys.executable}\\nimport os, sys\\nprint(os.getcwd(), \
*sys.argv[1:])\\n"
                            f"print({world['targets'][target].get('text', '[  PASSED  ] 1 \
test.')!r})\\nsys.exit({world['targets'][target].get('code', 0)})\\n")
            path.chmod(0o755)


if "--build" in words:
    build()
elif "cmake" in words and "-B" in words:
    configure()
"""
RELEASES = {
    "repos/google/googletest/releases/latest": "v1.17.0",
    "repos/llvm/llvm-project/releases/latest": "llvmorg-23.1.8",
}


@pytest.fixture()
def run_script(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> Callable[..., SimpleNamespace]:
    def run(name: str, *arguments: str) -> SimpleNamespace:
        monkeypatch.setattr(sys, "argv", [name, *arguments])
        with pytest.raises(SystemExit) as stop:
            runpy.run_path(str(SCRIPTS / name), run_name="__main__")
        printed = capsys.readouterr()
        return SimpleNamespace(code=stop.value.code, out=printed.out.splitlines(), err=printed.err)

    return run


@pytest.fixture()
def start() -> Callable[..., SimpleNamespace]:
    def run(name: str, *arguments: str, **environment: str) -> SimpleNamespace:
        done = subprocess.run(
            [sys.executable, str(SCRIPTS / name), *arguments],
            capture_output=True,
            text=True,
            check=False,
            env={**os.environ, **environment},
        )
        return SimpleNamespace(code=done.returncode, out=done.stdout.splitlines(), err=done.stderr)

    return run


@pytest.fixture(name="git")
def fixture_git(monkeypatch: pytest.MonkeyPatch) -> Callable[..., str]:
    for name in [name for name in os.environ if name.startswith("GIT_")]:
        monkeypatch.delenv(name)
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", os.devnull)
    monkeypatch.setenv("GIT_CONFIG_SYSTEM", os.devnull)

    def run(folder: Path, *arguments: str) -> str:
        return subprocess.run(
            ["git", "-C", str(folder), *arguments], capture_output=True, text=True, check=True
        ).stdout

    return run


@pytest.fixture(name="program")
def fixture_program(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Callable[[str, str], Path]:
    folder = tmp_path / "programs"
    folder.mkdir()
    monkeypatch.setenv("PATH", f"{folder}{os.pathsep}{os.environ['PATH']}")

    def write(name: str, script: str) -> Path:
        path = folder / name
        path.write_text(f"#!{sys.executable}\nimport json\nimport os\nimport sys\n{script}\n")
        path.chmod(0o755)
        return path

    return write


@pytest.fixture(name="repository")
def fixture_repository(
    tmp_path: Path, git: Callable[..., str], monkeypatch: pytest.MonkeyPatch
) -> Path:
    origin, root = tmp_path / "origin.git", tmp_path / "repository"
    git(tmp_path, "init", "--quiet", "--bare", "--initial-branch=main", str(origin))
    git(tmp_path, "init", "--quiet", "--initial-branch=main", str(root))
    git(root, "config", "user.name", "A Tester")
    git(root, "config", "user.email", "tester@example.com")
    git(root, "remote", "add", "origin", str(origin))
    monkeypatch.chdir(root)
    return root


@pytest.fixture()
def push(repository: Path, git: Callable[..., str]) -> Callable[[dict[str, str]], str]:
    def send(files: dict[str, str]) -> str:
        for name, text in files.items():
            (repository / name).parent.mkdir(parents=True, exist_ok=True)
            (repository / name).write_text(text)
        git(repository, "add", "--all")
        git(repository, "commit", "--quiet", "--message", "A change")
        git(repository, "push", "--quiet", "--set-upstream", "origin", "main")
        return git(repository, "rev-parse", "HEAD").strip()

    return send


@pytest.fixture()
def tools(
    tmp_path: Path,
    program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> SimpleNamespace:
    world, log = tmp_path / "tools.json", tmp_path / "tools.log"
    log.touch()
    monkeypatch.setenv("TOOLS_WORLD", str(world))
    monkeypatch.setenv("TOOLS_LOG", str(log))
    monkeypatch.setenv("DELTAHDL_GOOGLETEST_URL", "")
    monkeypatch.delenv("DELTAHDL_GOOGLETEST_URL")
    program("gh", f"print({RELEASES!r}[sys.argv[2]])")
    for name in ("cmake", "ninja"):
        program(name, TOOL)

    def serve(**given: Any) -> None:
        world.write_text(json.dumps({"targets": {}, **given}))

    serve()
    return SimpleNamespace(
        serve=serve, calls=lambda: [json.loads(line) for line in log.read_text().splitlines()]
    )
