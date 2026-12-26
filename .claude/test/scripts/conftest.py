import json
import os
import runpy
import subprocess
import sys
import time
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

SCRIPTS = Path(__file__).resolve().parents[2] / "scripts"
sys.path.insert(0, str(SCRIPTS))

WORKFLOW = """---
jobs:
  build:
    runs-on: ubuntu-latest
name: {name}
on:
  push:
    branches:
      - main
    paths:
      - {watched}
  workflow_dispatch:
"""
BOX = """namespace delta {

int Box::Size() const {
  return size_;
}

int Box::Area() const {
  return size_ * size_;
}

}
"""

GH = """
from urllib.parse import parse_qs, urlsplit

path = os.environ["GITHUB_WORLD"]
with open(path) as source:
    world = json.load(source)
arguments = sys.argv[1:]


def step(answers):
    answer = answers.pop(0) if len(answers) > 1 else answers[0]
    with open(path, "w") as target:
        json.dump(world, target)
    return answer


def rest(address):
    place = urlsplit(address)
    if place.path.endswith("/annotations"):
        said = world["notes"].get(place.path.split("/")[-2], [])
        return json.dumps([{"message": note} for note in said])
    if not place.path.endswith("/jobs"):
        return world["api"][address]
    query = {name: int(values[0]) for name, values in parse_qs(place.query).items()}
    jobs = world["jobs"][place.path.split("/")[-2]]
    return json.dumps(jobs[(query["page"] - 1) * query["per_page"]:query["page"] * \
query["per_page"]])


if arguments[0] == "api":
    print(rest(arguments[1]))
elif arguments[:2] == ["auth", "token"]:
    print("a-secret")
elif arguments == ["repo", "view", "--json", "nameWithOwner", "-q", ".nameWithOwner"]:
    print("owner/deltahdl")
elif "--commit" in arguments:
    print(json.dumps(step(world["runs"])))
elif arguments[:2] == ["run", "list"]:
    print(json.dumps(world["earlier"]))
elif arguments[:2] == ["issue", "list"]:
    print(json.dumps(world["issues"]))
else:
    sys.exit(f"unknown command {arguments}")
"""

CURL = """
with open(os.environ["GITHUB_WORLD"]) as source:
    world = json.load(source)
job = sys.argv[-1].split("/")[-2]
if sys.stdin.read() != "Authorization: Bearer a-secret\\n" or job not in world["logs"]:
    sys.exit("curl: (22) The requested URL returned error: 404")
print("\\n".join("2026-12-15T04:57:35.2832221Z " + line for line in world["logs"][job]))
"""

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
    (folder / "compile_commands.json").write_text(json.dumps(world["units"]))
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


if words[:2] == ["docker", "info"]:
    print(world["docker"])
elif "deltahdl-lint:base" in words and words[1] == "run":
    print(world["policy"])
elif "run-clang-tidy" in words:
    sys.exit(world["tidy"].get(Path(next(word for word in words if \
word.startswith("-config-file="))).name, 0))
elif "clang-include-cleaner" in words:
    text, code = world["includes"].get(Path(words[-1]).name, ["", 0])
    print(text)
    sys.exit(code)
elif "--build" in words:
    build()
elif "cmake" in words and "-B" in words:
    configure()
"""
README = """| Image | Label |
| Ubuntu 26.04<br>![badge](https://example.com/26) | x64 | `ubuntu-latest` or `ubuntu-26.04` |
| Ubuntu 26.04 Arm64<br>![badge](https://example.com/26-arm) | arm64 | `ubuntu-26.04-arm` |
| Ubuntu 24.04<br>![badge](https://example.com/24) | x64 | `ubuntu-24.04` |
"""
RELEASES = {
    "repos/google/googletest/releases/latest": "v1.17.0",
    "repos/llvm/llvm-project/releases/latest": "llvmorg-23.1.2",
    "repos/actions/runner-images/readme": README,
    "repos/actions/runner-images/contents/images/ubuntu/toolsets/toolset-2604.json": (
        '{"gcc": {"versions": ["g++-9", "g++-15", "g++-14"]}}'
    ),
}


@pytest.fixture(name="run_script")
def fixture_run_script(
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
def judge(
    run_script: Callable[..., SimpleNamespace], monkeypatch: pytest.MonkeyPatch
) -> Callable[..., SimpleNamespace]:
    waits: list[float] = []
    monkeypatch.setattr(time, "sleep", waits.append)

    def run(*arguments: str) -> SimpleNamespace:
        result = run_script("judge_run.py", *arguments)
        result.waited = sum(waits)
        result.verdict = [line for line in result.out if line.startswith("VERDICT")]
        return result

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


@pytest.fixture(name="push")
def fixture_push(repository: Path, git: Callable[..., str]) -> Callable[[dict[str, str]], str]:
    def send(files: dict[str, str]) -> str:
        for name, text in files.items():
            (repository / name).parent.mkdir(parents=True, exist_ok=True)
            (repository / name).write_text(text)
        git(repository, "add", "--all")
        git(repository, "commit", "--quiet", "--message", "A change")
        git(repository, "push", "--quiet", "--set-upstream", "origin", "main")
        return git(repository, "rev-parse", "HEAD").strip()

    return send


@pytest.fixture(name="github")
def fixture_github(
    tmp_path: Path, program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch
) -> Callable[..., None]:
    world = tmp_path / "github.json"
    monkeypatch.setenv("GITHUB_WORLD", str(world))
    program("gh", GH)
    program("curl", CURL)

    def serve(runs: Any = ((),), jobs: Any = None, logs: Any = None, **more: Any) -> None:
        world.write_text(
            json.dumps({
                "runs": runs,
                "jobs": jobs or {},
                "logs": logs or {},
                "earlier": (),
                "api": {},
                "notes": {},
                "issues": (),
                **more,
            })
        )

    return serve


@pytest.fixture()
def tools(
    tmp_path: Path,
    program: Callable[[str, str], Path],
    github: Callable[..., None],
    monkeypatch: pytest.MonkeyPatch,
) -> SimpleNamespace:
    world, log = tmp_path / "tools.json", tmp_path / "tools.log"
    log.touch()
    monkeypatch.setenv("TOOLS_WORLD", str(world))
    monkeypatch.setenv("TOOLS_LOG", str(log))
    monkeypatch.setenv("DELTAHDL_GOOGLETEST_URL", "")
    monkeypatch.delenv("DELTAHDL_GOOGLETEST_URL")
    github(api=RELEASES)
    for name in ("cmake", "docker", "ninja"):
        program(name, TOOL)

    def serve(**given: Any) -> None:
        standard = {
            "units": [],
            "targets": {},
            "docker": "8 4000000000",
            "policy": "clang-tidy-23:\n  Installed: (none)\n  Candidate: 1:23.1.2~1\n",
            "tidy": {},
            "includes": {},
        }
        world.write_text(json.dumps({**standard, **given}))

    serve()
    return SimpleNamespace(
        serve=serve, calls=lambda: [json.loads(line) for line in log.read_text().splitlines()]
    )


@pytest.fixture()
def pushed(push: Callable[[dict[str, str]], str]) -> str:
    push({
        "src/box.cpp": BOX.replace("size_ * size_", "0"),
        "README.md": "A repository.\n",
        ".github/workflows/deltahdl.yml": WORKFLOW.format(name="deltahdl", watched="src/**"),
        ".github/workflows/markdownlint.yml": WORKFLOW.format(
            name="markdownlint", watched="'**/*.md'"
        ),
    })
    return push({"src/box.cpp": BOX})


@pytest.fixture()
def job() -> Callable[..., dict[str, Any]]:
    def make(name: str, conclusion: str | None = "success", number: int = 1) -> dict[str, Any]:
        status = "completed" if conclusion else "in_progress"
        return {"id": number, "name": name, "status": status, "conclusion": conclusion}

    return make


@pytest.fixture()
def ci_run() -> Callable[..., dict[str, Any]]:

    def make(
        number: int = 7, conclusion: str | None = "success", name: str = "deltahdl"
    ) -> dict[str, Any]:
        status = "completed" if conclusion else "in_progress"
        return {
            "databaseId": number,
            "workflowName": name,
            "status": status,
            "conclusion": conclusion,
        }

    return make
