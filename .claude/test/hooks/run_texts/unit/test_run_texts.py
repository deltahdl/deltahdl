from pathlib import Path

import pytest

import run_texts
import shell_reader
from shell_steps import Shell

PYTHON = "import subprocess\nsubprocess.run(['ls', 'b'])\n"


@pytest.fixture(name="root")
def fixture_root(tmp_path: Path) -> Path:
    files = {
        "a.sh": "ls b\n",
        "a.py": PYTHON,
        "broken.py": "subprocess.run(\n",
        "a.pl": "system('ls b')\n",
        "outer.sh": "bash a.sh\n",
        "again.sh": "bash again.sh; ls b\n",
        "args.sh": "ls $1\n",
        "loop.sh": "for s in a; do bash $s.sh; done\n",
        ".claude/scripts/a.sh": "ls b\n",
    }
    for name, text in files.items():
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / name).write_text(text)
    return tmp_path


def runs(command: str, root: Path) -> list[list[str]]:
    tokens = shell_reader.read(command)
    found = run_texts.every_run(Shell.first(tokens, root, root), tokens)
    return [[at.variables.filled(word) for word in words] for at, words in found]


@pytest.mark.parametrize("command", [
    "ls b",
    "bash -c 'ls b'",
    "bash -lc 'ls b'",
    "bash <<'EOF'\nls b\nEOF",
    "bash <<< 'ls b'",
    "bash -c \"bash -c 'ls b'\"",
    "eval ls b",
    "git rebase --exec 'ls b' main",
    f"python3 -c \"{PYTHON}\"",
    f"python3 <<'EOF'\n{PYTHON}EOF",
    "bash a.sh",
    "source a.sh",
    ". ./a.sh",
    "./a.sh",
    "nohup ./a.sh",
    "python3 a.py",
    "bash outer.sh",
    "bash again.sh",
    "bash args.sh b",
    "cat > new.sh <<'EOF'\nls b\nEOF\nbash new.sh",
    "echo 'ls b' > new.sh && ./new.sh",
    "for s in a; do bash $s.sh; done",
    "for s in a; do ./$s.sh; done",
    "for s in a; do nohup bash $s.sh; done",
    "for s in a; do python3 $s.py; done",
    "for s in b; do bash args.sh $s; done",
    "for s in b; do bash -c \"ls $s\"; done",
    "for s in a; do bash -c \"./$s.sh\"; done",
    "for s in -c; do bash $s 'ls b'; done",
    "for s in bash; do $s -c 'ls b'; done",
    "bash -c 'for s in a; do bash $s.sh; done'",
    "bash loop.sh",
])
def test_a_program_is_found_however_the_command_starts_it(command: str, root: Path) -> None:
    assert ["ls", "b"] in runs(command, root)


@pytest.mark.parametrize("command", [
    "echo 'ls b'",
    "cat a.sh",
    "bash none.sh",
    "for s in none args; do bash $s.sh; done",
    "for s in $(ls); do bash $s; done",
    "bash .claude/scripts/a.sh",
    "python3 broken.py",
    "perl a.pl",
    "cat > new.sh <<'EOF'\nls b\nEOF",
])
def test_a_text_nothing_runs_starts_no_program(command: str, root: Path) -> None:
    assert ["ls", "b"] not in runs(command, root)


def test_a_folder_the_command_moved_to_is_the_one_its_text_starts_in(root: Path) -> None:
    tokens = shell_reader.read("cd /elsewhere && bash -c 'ls b'")
    found = run_texts.every_run(Shell.first(tokens, root, root), tokens)
    folders = [at.command.cwds for at, words in found if words == ["ls", "b"]]
    assert folders == [{Path("/elsewhere")}]
