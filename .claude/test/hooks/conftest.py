import fcntl
import importlib
import io
import json
import os
import runpy
import subprocess
import sys
from collections.abc import Callable, Iterable, Iterator
from pathlib import Path
from typing import Any

import pytest

CLAUDE = Path(__file__).resolve().parents[2]
HOOKS = CLAUDE / "hooks"
sys.path[:0] = [str(HOOKS), str(CLAUDE / "scripts")]

MAIN_TEXT = "int main() { return 0; }\n"
SESSION = "a-session"


@pytest.fixture(name="scratch")
def fixture_scratch(tmp_path: Path) -> Path:
    folder = tmp_path / "scratch"
    folder.mkdir()
    return folder


@pytest.fixture(name="run_hook")
def fixture_run_hook(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> Callable[..., str]:
    def run(name: str, event: dict[str, Any], *arguments: str) -> str:
        monkeypatch.setattr(sys, "argv", [name, *arguments])
        monkeypatch.setattr(sys, "stdin", io.StringIO(json.dumps({"session_id": SESSION, **event})))
        runpy.run_path(str(HOOKS / name), run_name="__main__")
        return capsys.readouterr().out

    return run


@pytest.fixture()
def exit_code(run_hook: Callable[..., str]) -> Callable[..., Any]:
    def run(name: str, *arguments: str) -> Any:
        try:
            run_hook(name, {}, *arguments)
        except SystemExit as stop:
            return stop.code
        return None

    return run


@pytest.fixture(name="answer")
def fixture_answer(run_hook: Callable[..., str]) -> Callable[..., dict[str, Any]]:
    def run(name: str, event: dict[str, Any], *arguments: str) -> dict[str, Any]:
        printed = run_hook(name, event, *arguments)
        return json.loads(printed)["hookSpecificOutput"] if printed.strip() else {}

    return run


@pytest.fixture()
def listed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Callable[..., None]:
    folder = tmp_path / "home/.claude/tasks" / SESSION
    folder.mkdir(parents=True)
    monkeypatch.setenv("HOME", str(tmp_path / "home"))

    def leave(
        number: int,
        subject: str,
        status: str = "in_progress",
        after: tuple[int, ...] = (),
        about: str = "",
    ) -> None:
        held = {
            "id": str(number),
            "subject": subject,
            "description": about,
            "status": status,
            "blockedBy": [str(each) for each in after],
        }
        (folder / f"{number}.json").write_text(json.dumps(held))

    return leave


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
    files = {
        "src/main.cpp": MAIN_TEXT,
        "src/CMakeLists.txt": "add_library(deltahdl\n  main.cpp\n  spare.cpp\n)\n",
        "src/spare.cpp": "static int Spare() { return 1; }\n",
        "test/src/unit/test_main.cpp": "TEST(Main, Returns) { EXPECT_EQ(1, 1); }\n",
        "scripts/tool.py": "VALUE = 1\n",
        "README.md": "A repository.\n",
    }
    for name, text in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    git(root, "add", "--all")
    git(root, "commit", "--quiet", "--message", "Start")
    git(root, "push", "--quiet", "--set-upstream", "origin", "main")
    monkeypatch.setenv("CLAUDE_PROJECT_DIR", str(root))
    return root


@pytest.fixture()
def push_nothing(repository: Path, git: Callable[..., str]) -> Callable[[], str]:
    def run() -> str:
        git(repository, "commit", "--quiet", "--allow-empty", "--message", "Change nothing")
        git(repository, "push", "--quiet", "origin", "main")
        return git(repository, "rev-parse", "HEAD").strip()

    return run


@pytest.fixture
def other_case(tmp_path: Path) -> Path:
    root = tmp_path / "work"
    for folder in ("src", "test/src", "lib/cpp", "docs"):
        (root / folder).mkdir(parents=True)
    name_too(root / "SRC", root / "src")
    name_too(tmp_path / "WORK", root)
    return root


def name_too(other: Path, plain: Path) -> None:
    if not other.exists():
        other.symlink_to(plain)


@pytest.fixture
def other_source(repository: Path) -> str:
    if not (repository / "SRC").exists():
        (repository / ".git/info/exclude").write_text("SRC\n")
        name_too(repository / "SRC", repository / "src")
    return "SRC/main.cpp"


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


@pytest.fixture()
def reasons(bash: Callable[..., dict[str, Any]]) -> Callable[..., str]:
    def run(command: str, **more: Any) -> str:
        return str(bash(command, **more).get("permissionDecisionReason", ""))

    return run


@pytest.fixture()
def ci_runs(repository: Path) -> Iterator[None]:
    with (repository / ".git/judge_run.lock").open("w") as held:
        fcntl.flock(held, fcntl.LOCK_EX)
        yield


@pytest.fixture()
def deltahdl_runs(repository: Path) -> Iterator[None]:
    with (repository / ".git/deltahdl_run.lock").open("w") as held:
        fcntl.flock(held, fcntl.LOCK_EX)
        yield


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


GH = """
told = {told!r}
if sys.argv[1] == "issue":
    print({numbered!r})
else:
    print(next((told[label] for label in told if f'"{{label}}"' in sys.argv[-1]), told["hooks"]))
"""


@pytest.fixture(name="on_github")
def fixture_on_github(program: Callable[[str, str], Path]) -> Callable[..., None]:
    def leave(
        *about_hooks: int, state: str = "OPEN", gaps: Iterable[int] = (), bare: Iterable[int] = ()
    ) -> None:
        free: dict[str, Any] = {"labels": {"nodes": []}, "blockedBy": {"nodes": []}}
        found = {f"i{number}": {"state": "OPEN", **free} for number in bare}
        found["i5"] = {"state": state, **free}
        told = {}
        for label, numbers in (("hooks", about_hooks), ("assert-coverage-unit-tests", gaps)):
            nodes = [{"number": number, "state": "OPEN", **free} for number in numbers]
            page = {"nodes": nodes, "pageInfo": {"hasNextPage": False, "endCursor": None}}
            told[label] = json.dumps({"data": {"repository": {**found, "issues": page}}})
        numbered = json.dumps([{"number": number} for number in bare])
        program("gh", GH.format(told=told, numbered=numbered))

    return leave


@pytest.fixture(name="owing")
def fixture_owing(
    repository: Path, git: Callable[..., str], on_github: Callable[..., None]
) -> Callable[[str], str]:
    def leave(state: str) -> str:
        (repository / "README.md").write_text("Changed.\n")
        git(repository, "commit", "--quiet", "--all", "--message", "Change it\n\nRefs #5")
        git(repository, "push", "--quiet", "origin", "main")
        sha = git(repository, "rev-parse", "HEAD").strip()
        on_github(state=state)
        gap = {"name": "Area", "said": "assert-coverage-unit-tests: line 3", "charged": sha}
        (repository / ".git/judge_run.json").write_text(json.dumps({"sha": sha, "stops": [gap]}))
        return sha

    return leave


@pytest.fixture()
def unjudged(owing: Callable[[str], str], repository: Path, git: Callable[..., str]) -> str:
    owing("OPEN")
    git(repository, "commit", "--quiet", "--allow-empty", "--message", "Change nothing")
    git(repository, "push", "--quiet", "origin", "main")
    return git(repository, "rev-parse", "HEAD").strip()


@pytest.fixture(name="clauses")
def fixture_clauses(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Callable[[str], Path]:
    cache = tmp_path / "cache"
    cache.mkdir()
    lrm = importlib.import_module("lrm")
    for module in (importlib.import_module("citations"), lrm):
        monkeypatch.setattr(module, "CACHE", cache)
    index_path: Callable[[str], Path] = lrm.index_path
    index_path("1800-2023").write_text(
        json.dumps({"6.18": 1, "11.4.14": 2, "26.3": 3, "A.10": 4})
    )
    index_path("1800.2-2020").write_text(json.dumps({"5.3": 1}))
    return index_path


@pytest.fixture()
def declare(scratch: Path, clauses: Callable[[str], Path]) -> Callable[..., dict[str, Any]]:
    citations = importlib.import_module("citations")
    known = json.loads(clauses("1800-2023").read_text())
    event = {"scratchpad_dir": str(scratch)}

    def record(*names: str, reason: str | None = None) -> dict[str, Any]:
        if not known.keys() >= set(names):
            raise ValueError(f"the made-up index does not hold every one of {names}")
        stamps = scratch / "hook_stamps"
        stamps.mkdir(parents=True, exist_ok=True)
        with (stamps / citations.LEDGER).open("a") as ledger:
            ledger.writelines(f"1800-2023 {name} 1 1\n" for name in names)
        work = {"none": reason} if reason else [["1800-2023", name] for name in names]
        (stamps / citations.WORK).write_text(json.dumps(work))
        return event

    return record
