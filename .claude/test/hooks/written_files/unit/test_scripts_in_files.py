from pathlib import Path

import pytest

import written_files

S = "src/main.cpp"
WRITES = f"from pathlib import Path\nPath('{S}').write_text('')\n"


@pytest.fixture(name="away")
def fixture_away(tmp_path: Path) -> Path:
    for name in ("work/src", "away"):
        (tmp_path / name).mkdir(parents=True)
    return tmp_path / "away"


def written(command: str, away: Path) -> list[str]:
    root = away.parent / "work"
    return written_files.written_scope_paths(command.replace("AWAY", str(away)), root, root)


@pytest.mark.parametrize(("text", "command"), [
    (WRITES, "python3 AWAY/a"),
    ("import sys\nopen(sys.argv[1], 'w')\n", f"python3 AWAY/a {S}"),
    (f"import subprocess\nsubprocess.run(['rm', '{S}'])\n", "python3 AWAY/a"),
    (f"rm {S}\n", "bash AWAY/a"),
    ("rm $1\n", f"bash AWAY/a {S}"),
    ("rm ${2}\n", f"bash AWAY/a b {S}"),
    (f"cd src\nrm {Path(S).name}\n", "bash AWAY/a"),
    (f"cd /tmp\nrm AWAY/../work/{S}\n", "bash AWAY/a"),
    (f"rm {S}\n", "sh AWAY/a"),
    (f"rm {S}\n", ". AWAY/a"),
    (f"rm {S}\n", "source AWAY/a"),
    (f"rm {S}\n", "AWAY/a"),
    (f"rm {S}\n", "xargs bash AWAY/a"),
    (f"#!/usr/bin/env python3\n{WRITES}", "AWAY/a"),
    (f"unlink '{S}';\n", "perl AWAY/a"),
    (f"File.delete('{S}')\n", "ruby AWAY/a"),
    (f"fs.unlinkSync('{S}')\n", "node AWAY/a"),
    (f"rm {S}\nbash \"$0\"\n", "bash AWAY/a"),
    (f"rm {S}\nbash < AWAY/a\n", "bash AWAY/a"),
    (f"rm {S}\n", "for s in a; do bash AWAY/$s; done"),
    (f"rm {S}\n", "for s in b a; do bash AWAY/$s; done"),
    (f"rm {S}\n", "for s in bash; do $s AWAY/a; done"),
    (f"rm {S}\n", "for s in a; do AWAY/$s; done"),
    (f"rm {S}\n", "for s in a; do bash -c \"AWAY/$s\"; done"),
    (WRITES, "for s in a; do python3 AWAY/$s; done"),
    (f"rm {S}\n", "s=AWAY/a; bash < $s"),
    (f"rm {S}\n", "for s in a; do bash < AWAY/$s; done"),
    (WRITES, "s=AWAY/a; python3 - < $s"),
    (f"rm {S}\n", "bash -c 'bash $1' x AWAY/a"),
    (f"rm {S}\n", "bash -c 'bash \"$@\"' x AWAY/a"),
    ("rm \"$@\"\n", f"bash AWAY/a {S}"),
    (f"rm {S}\n", "cp AWAY/a AWAY/b; bash AWAY/b"),
    (f"rm {S}\n", "mv AWAY/a AWAY/b; bash AWAY/b"),
    (WRITES, "ln -s AWAY/a AWAY/b; python3 AWAY/b"),
    (f"rm {S}\n", "cat AWAY/a | bash"),
    (f"rm {S}\n", "cat < AWAY/a | bash"),
    (f"rm {S}\n", "bash <(cat AWAY/a)"),
    ("rm $1\n", f"bash <(cat AWAY/a) {S}"),
    (f"rm {S}\n", "eval \"$(cat AWAY/a)\""),
    (f"rm {S}\n", "cat AWAY/a > AWAY/b; bash AWAY/b"),
    (WRITES, "cat AWAY/a | python3 -"),
    (WRITES, "python3 <(cat AWAY/a)"),
    (f"rm {S}\ncat AWAY/a | bash\n", "bash AWAY/a"),
])
def test_a_script_that_changes_a_source_file_names_it(
    text: str, command: str, away: Path
) -> None:
    (away / "a").write_text(text.replace("AWAY", str(away)))
    assert written(command, away) == [S]


@pytest.mark.parametrize("command", [
    f"cat > AWAY/b.py <<'EOF'\n{WRITES}EOF\npython3 AWAY/b.py",
    f"echo 'cd src && rm {Path(S).name}' > AWAY/b.sh; bash AWAY/b.sh",
    f"echo 'rm $1' > AWAY/b.sh && for f in 1 2; do bash AWAY/b.sh {S}; done",
])
def test_a_script_the_command_writes_before_it_runs_it_is_read(command: str, away: Path) -> None:
    assert written(command, away) == [S]


@pytest.mark.parametrize("text", [
    f"from pathlib import Path\nPath('/tmp/a').write_text(Path('{S}').read_text())\n",
    "from pathlib import Path\nfor p in unknown():\n    Path(p).write_text('')\n",
    "print('a'",
])
def test_a_python_script_that_changes_no_source_file_goes_through(text: str, away: Path) -> None:
    (away / "a").write_text(text)
    assert not written("python3 AWAY/a", away)


@pytest.mark.parametrize("text", [f"cat {S}\n", "rm $(ls)\n", f"cp {S} \"$1\"\n", "echo rm\n"])
def test_a_shell_script_that_changes_no_source_file_goes_through(text: str, away: Path) -> None:
    (away / "a").write_text(text)
    assert not written("bash AWAY/a /tmp/b", away)


def test_a_path_that_is_not_known_counts_where_the_script_names_a_source_file(away: Path) -> None:
    (away / "a").write_text(f"NAME = '{S}'\nopen(unknown(), 'w')\n")
    assert written("python3 AWAY/a", away) == ["$ in a (a path the hook cannot resolve)"]


@pytest.mark.parametrize(("text", "expected"), [
    ("import os\nos.system(open('AWAY/n.md').read())\n", [S]),
    ("import os\nos.system(open('AWAY/other.md').read())\n", []),
])
def test_a_saved_text_is_searched_when_a_script_names_its_file(
    text: str, expected: list[str], away: Path
) -> None:
    (away / "a").write_text(text.replace("AWAY", str(away)))
    command = f"cat > AWAY/n.md <<'EOF'\nrm {S}\nEOF\npython3 AWAY/a"
    assert written(command, away) == expected
