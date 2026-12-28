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
        "self.sh": "bash < self.sh; ls b\n",
        "named.sh": "s=named.sh; bash < $s; ls b\n",
        "one.sh": "bash < two.sh\n",
        "two.sh": "bash < one.sh; ls b\n",
        "idle.sh": "bash < idle.sh; ls c\n",
        "pipe.sh": "cat pipe.sh | bash; ls b\n",
        "sub.sh": "bash <(cat sub.sh); ls b\n",
        "eval.sh": "eval \"$(cat eval.sh)\"; ls b\n",
        "copy.sh": "cat copy.sh > copy.sh; bash copy.sh; ls b\n",
        "c.sh": "ls c\n",
        "self.py": f"{PYTHON}subprocess.run('python3 - < self.py', shell=True)\n",
        "args.sh": "ls $1\n",
        "loop.sh": "for s in a; do bash $s.sh; done\n",
        "first.sh": "bash $1\n",
        "every.sh": "bash \"$@\"\n",
        "each.sh": "for s; do bash $s; done\n",
        "later.sh": "shift; bash $1\n",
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
    "bash self.sh",
    "bash < self.sh",
    "bash named.sh",
    "bash one.sh",
    "bash < two.sh",
    "python3 - < self.py",
    "bash args.sh b",
    "cat > new.sh <<'EOF'\nls b\nEOF\nbash new.sh",
    "echo 'ls b' > new.sh && ./new.sh",
    "bash < a.sh",
    "s=a.sh; bash < $s",
    "s=a; bash < $s.sh",
    "s=.; bash < \"$s/a.sh\"",
    "for s in a; do bash < $s.sh; done",
    "s=a.py; python3 < $s",
    "s=b; bash <<EOF\nls $s\nEOF",
    "s=b; bash <<EOF\nls ${s}\nEOF",
    "s=b; bash <<< \"ls $s\"",
    "for s in b; do bash <<EOF\nls $s\nEOF\ndone",
    "for s in a; do bash <<EOF\nbash $s.sh\nEOF\ndone",
    "for s in b; do bash <<< \"ls $s\"; done",
    "bash <<EOF\nfor s in a; do bash \\$s.sh; done\nEOF",
    "bash <<EOF\nls b\necho $(date)\nEOF",
    "bash <<< \"ls b; echo $x\"",
    "cat a.sh | bash",
    "cat c.sh a.sh | sh",
    "cat -u ./a.sh | bash",
    "head -5 a.sh | bash",
    "sed -n 1,5p a.sh | bash",
    "grep ls a.sh | bash",
    "cat < a.sh | bash",
    "s=a; cat $s.sh | bash",
    "for s in a c; do cat $s.sh | bash; done",
    "cat a.sh | tee d.sh | bash",
    "cat a.sh | sudo bash",
    "nohup cat a.sh | bash",
    "echo 'ls b' | bash",
    "echo \"$(cat a.sh)\" | bash",
    "bash <(cat a.sh)",
    "bash -x <(cat a.sh)",
    "bash < <(cat a.sh)",
    "source <(cat a.sh)",
    "bash <(echo 'ls b')",
    "bash <(cat args.sh) b",
    "bash <(bash <(cat a.sh))",
    "bash <(cat a.sh | tee d.sh)",
    "eval \"$(cat a.sh)\"",
    "eval cd . '&&' \"$(cat a.sh)\"",
    "bash -c \"$(cat a.sh)\"",
    "bash <<< \"$(cat a.sh)\"",
    "bash <<EOF\n$(cat a.sh)\nEOF",
    "cat a.sh > new.sh; bash new.sh",
    "cat c.sh a.sh >> new.sh; ./new.sh",
    "cat a.sh > new.sh; cat new.sh > last.sh; bash last.sh",
    "cat a.sh | tee new.sh; bash new.sh",
    "cat a.sh > new.sh; cat new.sh >> new.sh; bash new.sh",
    "cat a.sh > d.sh; cat d.sh > e.sh; cat e.sh > d.sh; bash e.sh",
    "bash -c 'bash $1' x a.sh",
    "bash -c 'bash $0' a.sh",
    "bash -c 'bash ${2}' x y a.sh",
    "bash -c 'bash \"$@\"' x a.sh",
    "bash -c 'bash \"$@\"' x -x a.sh",
    "bash -c 'bash $*' x a.sh",
    "bash -c '\"$@\"' x ls b",
    "bash -c 'for s; do bash $s; done' x c.sh a.sh",
    "bash -c 'for s in \"$@\"; do bash $s; done' x c.sh a.sh",
    "bash -c 'shift; bash $1' x c.sh a.sh",
    "bash -c 'bash -c \"bash $1\"' x a.sh",
    "s=a; bash -c 'bash $1' x $s.sh",
    "for s in a; do bash -c 'bash $1' x $s.sh; done",
    "bash -c \"$(cat first.sh)\" x a.sh",
    "bash -s a.sh <<< 'bash $1'",
    "bash -s a.sh <<'EOF'\nbash $1\nEOF",
    "bash -s a.sh < first.sh",
    "cat first.sh | bash -s a.sh",
    "bash first.sh a.sh",
    "bash every.sh a.sh",
    "bash every.sh -x a.sh",
    "bash every.sh first.sh a.sh",
    "bash each.sh c.sh a.sh",
    "bash later.sh c.sh a.sh",
    "source every.sh a.sh",
    "bash <(cat every.sh) a.sh",
    "cp a.sh new.sh; bash new.sh",
    "cp a.sh new.sh; ./new.sh",
    "mv a.sh new.sh && bash new.sh",
    "ln a.sh new.sh; bash new.sh",
    "ln -s a.sh new.sh; ./new.sh",
    "ln -s ../a.sh sub/new.sh; bash sub/new.sh",
    "ln -s ../a.sh sub; bash sub/a.sh",
    "install -m 755 a.sh new.sh; ./new.sh",
    "rsync a.sh new.sh; bash new.sh",
    "ditto a.sh new.sh; bash new.sh",
    "cp a.sh sub; bash sub/a.sh",
    "cp c.sh a.sh sub/; bash sub/a.sh",
    "cp -t sub a.sh; bash sub/a.sh",
    "cp -r . ../copy; bash ../copy/a.sh",
    "cp a.sh new.sh; mv new.sh last.sh; bash last.sh",
    "cp a.sh new.sh; cp new.sh a2.sh; cp a2.sh new.sh; bash new.sh",
    "s=a; cp $s.sh new.sh; bash new.sh",
    "for s in a; do cp $s.sh new.sh; done; bash new.sh",
    "nohup cp a.sh new.sh; bash new.sh",
    "echo 'ls b' > new.sh; mv new.sh last.sh; bash last.sh",
    "cat a.sh > new.sh; cp new.sh last.sh; bash last.sh",
    "cp a.sh new.sh; cat new.sh | bash",
    "cp a.sh new.sh; bash < new.sh",
    "cp a.sh new.sh; cat < new.sh | bash",
    "echo 'ls b' > new.sh; bash < new.sh",
    "echo 'ls b' > new.sh; s=new; bash < $s.sh",
    "cp a.py new.py; python3 new.py",
    "cp a.py new.py; python3 - < new.py",
    "cat < <(cat a.sh) | bash",
    "cat <<EOF | bash\n$(cat a.sh)\nEOF",
    "echo \"$(cat a.sh)\" > new.sh; bash new.sh",
    "echo 'ls b' > new.sh; cat new.sh | bash",
    "cat a.sh > new.sh; cat new.sh | bash",
    "cat a.py | python3",
    "cat a.py | python3 -",
    "python3 <(cat a.py)",
    "python3 - < <(cat a.py)",
    "bash pipe.sh",
    "bash sub.sh",
    "bash eval.sh",
    "bash copy.sh",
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
    "bash -c 'bash $1' x c.sh a.sh",
    "bash -c 'bash $1' x",
    "bash -c 'bash $1'",
    "bash -c 'echo \"$@\"' x ls b",
    "bash first.sh c.sh a.sh",
    "bash every.sh c.sh",
    "bash each.sh c.sh",
    "cp a.sh new.sh",
    "cp a.sh new.sh; cat new.sh",
    "cp a.sh new.sh; bash c.sh",
    "cp c.sh new.sh; bash new.sh",
    "cp a.sh; bash new.sh",
    "cp $1 new.sh; bash new.sh",
    "cp .claude/scripts/a.sh new.sh; bash new.sh",
    "cp a.sh sub; bash sub/c.sh",
    "cat a.sh | grep ls",
    "wc -l < a.sh | bash",
    "cat a.sh; bash c.sh",
    "cat a.sh | cat; echo c | bash",
    "cat a.sh > new.sh; bash c.sh",
    "bash c.sh <(cat a.sh)",
    "bash -c 'ls c' \"$(cat a.sh)\"",
    "cat c.sh | bash",
    "cat none.sh | bash",
    "cat $1 | bash",
    "cat .claude/scripts/a.sh | bash",
    "bash idle.sh",
    "bash none.sh",
    "for s in none args; do bash $s.sh; done",
    "s=none.sh; bash < $s",
    "bash < $1",
    "s=b; bash <<'EOF'\nls \\$s\nEOF",
    "s=b; bash <<'EOF'\nls $s\nEOF",
    "for s in $(ls); do bash $s; done",
    "bash .claude/scripts/a.sh",
    "python3 broken.py",
    "perl a.pl",
    "cat > new.sh <<'EOF'\nls b\nEOF",
])
def test_a_text_nothing_runs_starts_no_program(command: str, root: Path) -> None:
    assert ["ls", "b"] not in runs(command, root)


@pytest.mark.parametrize("command", [
    "bash <<EOF\nls $s\nEOF",
    "bash <<< 'ls b'",
    "s=b; bash <<'EOF'\nls $1\nEOF",
])
def test_a_text_in_which_nothing_is_filled_in_is_read_once(command: str, root: Path) -> None:
    assert [words[:1] for words in runs(command, root)].count(["ls"]) == 1


def test_a_text_is_read_as_it_stands_and_with_the_words_it_is_given(root: Path) -> None:
    found = runs("bash -c 'ls $1' x b", root)
    assert [words for words in found if words[0] == "ls"] == [["ls", "$1"], ["ls", "b"]]


def test_a_folder_the_command_moved_to_is_the_one_its_text_starts_in(root: Path) -> None:
    tokens = shell_reader.read("cd /elsewhere && bash -c 'ls b'")
    found = run_texts.every_run(Shell.first(tokens, root, root), tokens)
    folders = [at.command.cwds for at, words in found if words == ["ls", "b"]]
    assert folders == [{Path("/elsewhere")}]
