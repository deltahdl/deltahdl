from pathlib import Path

import pytest

import written_files

ROOT = Path("/work/repository")
S = "src/main.cpp"
ALL = ["src", "lib/cpp", "test/src"]
UNSURE = " (a path the hook cannot resolve)"


def written(command: str, root: Path = ROOT) -> list[str]:
    return written_files.written_scope_paths(command, root, root)


def python(*lines: str) -> str:
    imports = "import glob, fileinput, os, shutil, subprocess, sys\nfrom pathlib import Path"
    return "\n".join(["python3 - <<'EOF'", imports, *lines, "EOF"])


@pytest.mark.parametrize("line", [
    f"Path('{S}').write_text('')",
    f"p = Path('{S}')\np.write_text(p.read_text())",
    f"p = Path('{S}')\np.write_bytes(b'')",
    f"for p in ['{S}']: Path(p).write_text('')",
    f"def edit(name): Path('src', name).write_text('')\nedit('{Path(S).name}')",
    f"os.remove('{S}')",
    f"os.rename('/tmp/a', '{S}')",
    f"os.rename('{S}', '/tmp/a')",
    f"os.replace('/tmp/a', '{S}')",
    f"os.truncate('{S}', 0)",
    f"shutil.copy('/tmp/a', '{S}')",
    f"shutil.move('/tmp/a', '{S}')",
    f"for line in fileinput.input('{S}', inplace=True): pass",
    f"Path('/tmp/a').rename('{S}')",
    f"Path('/tmp/a').replace('{S}')",
    f"Path('{S}').touch()",
    f"subprocess.run(['git', 'checkout', '{S}'])",
    f"subprocess.run('rm {S}', shell=True)",
    f"subprocess.run(['rm', '{Path(S).name}'], cwd='src')",
    f"os.chdir('src')\nopen('{Path(S).name}', 'w')",
])
def test_a_python_text_that_changes_a_source_file_names_it(line: str) -> None:
    assert written(python(line)) == [S]


@pytest.mark.parametrize("mode", ["w", "wt", "w+b", "r+", "x", "a"])
def test_a_source_file_a_python_text_opens_to_write_is_named(mode: str) -> None:
    assert written(python(f"open('{S}', '{mode}')")) == [S]


@pytest.mark.parametrize(("command", "expected"), [
    (python("shutil.rmtree('src/driver')"), ["src/driver"]),
    (python("shutil.rmtree('src')"), ["src"]),
    (python("shutil.copy('/tmp/a.cpp', 'src')"), ["src"]),
    (python("for p in Path('src').rglob('*.h'): p.unlink()"), ["src"]),
    (python("for p in Path('src').iterdir(): p.unlink()"), ["src/*"]),
    (python("open(f'src/{x}', 'w')"), [f"src/${UNSURE}"]),
    ("find src -name '*.cpp' -delete", ["src"]),
    ("find . -name '*.cpp' -exec rm {} +", ALL),
    ("find src -exec sh -c 'rm {}' \\;", ["src"]),
    ("git ls-files src | xargs clang-format -i", ["src"]),
    ("git diff --name-only | xargs clang-format -i", ALL),
    ("ls src | xargs -I{} sh -c 'echo > src/{}'", [f"src/${UNSURE}"]),
    (f"for f in {S}; do perl -pi -e 's/a/b/' $f; done", ["${f}" + UNSURE]),
    ("ruby -e \"FileUtils.rm_rf('src/driver')\"", ["src/driver"]),
])
def test_a_text_that_names_a_folder_of_source_files_changes_it(
    command: str, expected: list[str]
) -> None:
    assert written(command) == expected


@pytest.mark.parametrize("command", [
    f"python3 -c \"open('{S}', 'w')\"",
    f"F={S}; python3 -c \"open('$F', 'w')\"",
    f"perl -pi -e 's/a/b/' {S}",
    f"perl -i.bak -pe 's/a/b/' {S}",
    f"perl -0pi -e 's/a/b/' {S}",
    f"echo {S} | xargs perl -pi -e 's/a/b/'",
    f"perl -e 'open(F, \">\", \"{S}\")'",
    f"ruby -pi -e 'gsub(/a/, \"b\")' {S}",
    f"ruby -e \"File.write('{S}', '')\"",
    f"gawk -i inplace '{{print}}' {S}",
    f"node -e \"fs.writeFileSync('{S}', '')\"",
    f"node -e \"const p = '{S}'; fs.writeFileSync(p, '')\"",
    f"bash -c 'rm {S}'",
    f"bash -c 'cd src; rm {Path(S).name}'",
    f"dash <<'E'\nrm {S}\nE",
    f"eval 'cd src; rm {Path(S).name}'",
])
def test_a_program_that_runs_a_text_names_the_source_file_it_changes(command: str) -> None:
    assert written(command) == [S]


@pytest.mark.parametrize("command", [
    python(f"Path('/tmp/a').write_text(Path('{S}').read_text())"),
    python(f"shutil.copy('{S}', '/tmp/a')"),
    python(f"open('{S}', 'rb')"),
    python("for p in Path('src').rglob('*.h'): print(p)"),
    f"perl -ne 'print' {S}",
    f"perl -pe 's/a/b/' {S} > /tmp/a",
    f"gawk '{{print}}' {S}",
    f"node -e \"fs.writeFileSync('/tmp/a', fs.readFileSync('{S}'))\"",
    f"ruby -e \"File.write('/tmp/a', File.read('{S}'))\"",
    "find src -name '*.cpp'",
    "git ls-files src | xargs wc -l",
    "git ls-files src | xargs clang-format --dry-run",
    "git ls-files docs | xargs touch",
    "find src -type f | xargs -I F cp F /tmp/x/",
    "bash",
    "bash /tmp/a.sh",
])
def test_a_text_that_only_reads_a_source_file_goes_through(command: str) -> None:
    assert not written(command)


@pytest.mark.parametrize(("name", "expected"), [("*.cpp", ["src"]), ("*.md", [])])
def test_find_changes_a_source_folder_that_holds_such_a_name(
    name: str, expected: list[str], tmp_path: Path
) -> None:
    (tmp_path / "src").mkdir()
    (tmp_path / S).touch()
    assert written(f"find src -name '{name}' -delete", tmp_path) == expected
