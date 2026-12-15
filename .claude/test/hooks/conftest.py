import io
import json
import os
import runpy
import subprocess
import sys
from pathlib import Path

import pytest

HOOKS = Path(__file__).resolve().parents[2] / "hooks"
sys.path.insert(0, str(HOOKS))

MAIN_TEXT = "int main() { return 0; }\n"


@pytest.fixture()
def scratch(tmp_path):
    folder = tmp_path / "scratch"
    folder.mkdir()
    return folder


@pytest.fixture()
def run_hook(monkeypatch, capsys):
    def run(name, event, *arguments):
        monkeypatch.setattr(sys, "argv", [name, *arguments])
        monkeypatch.setattr(sys, "stdin", io.StringIO(json.dumps(event)))
        runpy.run_path(str(HOOKS / name), run_name="__main__")
        return capsys.readouterr().out

    return run


@pytest.fixture()
def exit_code(run_hook):
    def run(name, *arguments):
        try:
            run_hook(name, {}, *arguments)
        except SystemExit as stop:
            return stop.code
        return None

    return run


@pytest.fixture()
def answer(run_hook):
    def run(name, event, *arguments):
        printed = run_hook(name, event, *arguments)
        return json.loads(printed)["hookSpecificOutput"] if printed.strip() else {}

    return run


@pytest.fixture()
def git(monkeypatch):
    for name in [name for name in os.environ if name.startswith("GIT_")]:
        monkeypatch.delenv(name)
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", os.devnull)
    monkeypatch.setenv("GIT_CONFIG_SYSTEM", os.devnull)

    def run(folder, *arguments):
        return subprocess.run(["git", "-C", str(folder), *arguments], capture_output=True, text=True, check=True).stdout

    return run


@pytest.fixture()
def repository(tmp_path, git, monkeypatch):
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
def program(tmp_path, monkeypatch):
    folder = tmp_path / "programs"
    folder.mkdir()
    monkeypatch.setenv("PATH", f"{folder}{os.pathsep}{os.environ['PATH']}")

    def write(name, script):
        path = folder / name
        path.write_text(f"#!{sys.executable}\nimport json\nimport os\nimport sys\n{script}\n")
        path.chmod(0o755)
        return path

    return write


@pytest.fixture()
def clauses(tmp_path, monkeypatch):
    import citations

    cache = tmp_path / "cache"
    cache.mkdir()
    (cache / "1800-2023.index.json").write_text(json.dumps({"6.18": 1, "11.4.14": 2, "26.3": 3, "A.10": 4}))
    (cache / "1800.2-2020.index.json").write_text(json.dumps({"5.3": 1}))
    monkeypatch.setattr(citations, "CACHE", cache)
    return cache


@pytest.fixture()
def declare(scratch, clauses):
    import citations
    import rules

    event = {"scratchpad_dir": str(scratch)}

    def record(*names, reason=None):
        stamps = rules.stamp_dir(event)
        stamps.mkdir(parents=True, exist_ok=True)
        with (stamps / citations.LEDGER).open("a") as ledger:
            ledger.writelines(f"1800-2023 {name} 1 1\n" for name in names)
        work = {"none": reason} if reason else [["1800-2023", name] for name in names]
        (stamps / citations.WORK).write_text(json.dumps(work))
        return event

    return record
