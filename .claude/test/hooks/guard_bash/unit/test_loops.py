from pathlib import Path

import pytest

import guard_bash

RUN = "../../deltahdl_$p $p.sv"
MANY = " ".join(f"a{number}" for number in range(40))


def taken(command: str, root: Path) -> bool:
    data = {"cwd": str(root), "tool_input": {"command": command}}
    found = {name for name in ("commit", "push") if guard_bash.called(data, name)}
    calls = [call for call in guard_bash.git_calls(command, root, root) if call.may_be("push")]
    return bool(found or calls)


@pytest.mark.parametrize("command", [
    f"for p in main hidden; do {RUN}; done",
    f"for p in main hidden\ndo\n{RUN}\ndone",
    f"for p in 'main' \"hidden\"; do {RUN}; done",
    "for f in a b; do for p in main hidden; do ../../deltahdl_$p $f.sv; done; done",
    f"while true; do for p in main hidden; do {RUN}; done; done",
    f"for p in main hidden; do while true; do {RUN}; done; done",
    f"if true; then for p in main hidden; do {RUN}; done; fi",
    f"for p in main hidden; do if true; then {RUN}; fi; done",
    f"{{ for p in main hidden; do {RUN}; done; }}",
    f"for p in main hidden; do {{ {RUN}; }}; done",
    f"echo $(for p in main hidden; do {RUN}; done)",
    f"for p in a b; do ls; done; for p in main hidden; do {RUN}; done",
    f"p=main; for p in main hidden; do {RUN}; done",
    "for p in ./a ./b; do $p $p.sv; done",
    "for p in a b; do nohup ./$p $p.sv; done",
    "for p in a b; do timeout 5 ./$p $p.sv; done",
    "D=b; for p in a b; do $D/$p $p.sv; done",
    "for p in echo printf; do $p $x; done",
])
def test_a_loop_none_of_whose_values_is_git_goes_through(command: str, tmp_path: Path) -> None:
    assert not taken(command, tmp_path)


@pytest.mark.parametrize("command", [
    "for p in ls git; do $p $x; done",
    "for p in ls /usr/bin/git; do $p $x; done",
    "for p in ls git; do $p push; done",
    "for p in s it; do g$p $x; done",
    "for a in g l; do for b in it s; do $a$b $x; done; done",
    "for p in ls; do $p; done; for p in git; do $p $x; done",
    "p=git; $p $x; for p in a b; do ls; done",
    "for p in a b; do p=git; $p $x; done",
    "for p in env nohup; do $p $x push; done",
    "for p in env nohup; do $p git push; done",
    "for p in eval bash; do $p $x push; done",
    "for p in echo printf; do $p git push; done",
    "for c in ls push; do git $c; done",
])
def test_a_loop_one_of_whose_values_can_run_git_is_taken_for_it(
    command: str, tmp_path: Path
) -> None:
    assert taken(command, tmp_path)


@pytest.mark.parametrize("command", [
    f"for p in $(cat list); do {RUN}; done",
    f"for p in a $x; do {RUN}; done",
    f"for p in *; do {RUN}; done",
    "for p in {git,ls}; do $p $x; done",
    "for p in 'git push' ls; do $p $x; done",
    "for p in '' a; do $p $x; done",
    "for p in; do $p $x; done",
    "for p; do $p $x; done",
    "for p do ls; $p $x; done",
    "for p\nin a b; do $p $x; done",
    "select p in a b; do $p $x; done",
    "echo for p in a b; $p $x",
    "for p in a b; do read p; $p $x; done",
    "for p in a b; do p+=c; $p $x; done",
    "for p in a b; do p=$(cat list); $p $x; done",
    "for p in a b; do eval \"$y\"; $p $x; done",
    "for p in a b; do source y; $p $x; done",
    "IFS=x; for p in gitxpush; do $p $x; done",
    "for p in a b; do ${p%x} $x; done",
    "for p in a b; do $p$y $x; done",
    f"for a in {MANY}; do for b in {MANY}; do $a$b $x; done; done",
])
def test_a_loop_over_what_the_hook_cannot_know_is_taken_for_git(
    command: str, tmp_path: Path
) -> None:
    assert taken(command, tmp_path)


@pytest.mark.parametrize("command", [
    "for p in git; do bash -c \"for p in a b; do $p $x; done\"; done",
    "for p in git; do eval \"for p in a b; do $p $x; done\"; done",
    "for p in git; do bash <<EOF\nfor p in a b; do $p $x; done\nEOF\ndone",
])
def test_a_loop_in_a_text_the_shell_filled_in_first_is_not_gone_by(
    command: str, tmp_path: Path
) -> None:
    assert taken(command, tmp_path)


@pytest.mark.parametrize(("command", "expected"), [
    ("for p in a b; do ./$p.sh $p; done", True),
    ("for p in a c; do ./$p.sh $p; done", False),
    ("for p in python3; do $p $p.py; done", True),
    ("for p in b; do bash $p.sh; done", True),
    ("for p in a b; do bash $p.sh; done", True),
    ("for p in a.sh b.sh; do bash \"$p\"; done", True),
    ("for p in a.sh b.sh; do timeout 5 bash $p > $p.out; done", True),
    ("for p in b; do bash -x $p.sh; done", True),
    ("for p in -x; do bash $p b.sh; done", True),
    ("for p in b; do ./$p.sh; done", True),
    ("for p in b; do . $p.sh; done", True),
    ("for p in b; do source ./$p.sh; done", True),
    ("for p in bash; do $p b.sh; done", True),
    ("for p in python3; do python3 $p.py; done", True),
    ("for p in python3; do $p python3.py; done", True),
    ("for p in python3; do $p starts.py; done", True),
    ("for p in .; do bash $p/b.sh; done", True),
    ("for p in .; do (cd $p && bash b.sh); done", True),
    ("for p in b; do bash -c \"./$p.sh\"; done", True),
    ("bash -c 'for p in b; do bash $p.sh; done'", True),
    ("bash loop.sh", True),
    ("for p in push; do bash given.sh $p; done", True),
    ("p=a; p=b; bash $p.sh", True),
    ("p=b; . ./$p.sh", True),
    ("p=b.sh; bash < $p", True),
    ("p=b.sh; cat < $p | bash", True),
    ("p=b; cat <<EOF | bash\nbash $p.sh\nEOF", True),
    ("p=a.sh; cat < $p | bash", False),
    ("for p in a b; do bash < $p.sh; done", True),
    ("p=push; bash <<EOF\ngit $p origin main\nEOF", True),
    ("p=b; bash <<EOF\nbash $p.sh\nEOF", True),
    ("bash <<< \"git push origin $x\"", True),
    ("bash <<EOF\nfor p in b; do bash \\$p.sh; done\nEOF", True),
    ("p=a.sh; bash < $p", False),
    ("for p in a c; do bash < $p.sh; done", False),
    ("for p in b; do git rebase --exec \"bash $p.sh\" main; done", True),
    ("for p in a; do git rebase --exec \"bash $p.sh\" main; done", False),
    ("D=.; for p in $D/a.sh $D/b.sh; do bash $p; done", True),
    ("for p in b.sh $(cat list); do bash $p; done", True),
    ("for p in a c; do bash $p.sh; done", False),
    ("for p in a c; do ./$p.sh; done", False),
    ("for p in bash; do $p a.sh; done", False),
    ("for p in log; do bash given.sh $p; done", False),
    ("for p in .; do (cd $p && bash a.sh); done", False),
    ("for p in a c; do bash -c \"./$p.sh\"; done", False),
    ("for p in $(cat list); do bash $p; done", False),
    ("for p in b.sh; do cat $p; done", False),
    ("cat b.sh | bash", True),
    ("cat a.sh b.sh | sh", True),
    ("cat b.sh | tee d.sh | bash", True),
    ("bash <(cat b.sh)", True),
    ("bash <(echo 'git push origin main')", True),
    ("eval \"$(cat b.sh)\"", True),
    ("cat b.sh > d.sh; bash d.sh", True),
    ("bash <(cat given.sh) push", True),
    ("cat python3.py | python3", True),
    ("bash -c 'bash $1' x b.sh", True),
    ("bash -c 'bash $0' b.sh", True),
    ("bash -c 'bash \"$@\"' x b.sh", True),
    ("bash -c '\"$@\"' x git push origin main", True),
    ("bash every.sh b.sh", True),
    ("bash every.sh given.sh push", True),
    ("bash -c 'git $1 origin main' x push", True),
    ("bash -c 'git $1 origin main'", True),
    ("bash -c 'git $1' x log", True),
    ("bash -c 'bash $1' x a.sh", False),
    ("bash -c 'bash $1'", False),
    ("bash every.sh a.sh", False),
    ("bash every.sh given.sh log", False),
    ("cp b.sh d.sh; bash d.sh", True),
    ("mv b.sh d.sh && ./d.sh", True),
    ("ln -s b.sh d.sh; bash d.sh", True),
    ("cp given.sh d.sh; bash d.sh push", True),
    ("cp a.sh d.sh; bash d.sh", False),
    ("cp given.sh d.sh; bash d.sh log", False),
    ("cp b.sh d.sh", False),
    ("(cat < b.sh) | bash", True),
    ("(cat <<EOF\ngit push origin main\nEOF\n) | bash", True),
    ("(cat < a.sh) | bash", False),
    ("cat a.sh | bash", False),
    ("cat b.sh | grep push", False),
    ("cat b.sh > d.sh", False),
    ("bash <(cat given.sh) log", False),
    ("cat pipe.sh | bash", True),
    ("bash self.sh", True),
    ("bash < self.sh", True),
    ("cat < self.sh | bash", True),
    ("bash idle.sh", False),
    ("python3 self.py", True),
    ("python3 - < self.py", True),
])
def test_a_script_a_value_names_is_read(command: str, expected: bool, tmp_path: Path) -> None:
    for name, text in {
        "a.sh": "ls\n",
        "b.sh": "git push origin main\n",
        "c.sh": "ls\n",
        "python3.py": "import os\nos.system('git push origin main')\n",
        "starts.py": "import os\nos.system('bash b.sh')\n",
        "loop.sh": "for p in b; do bash $p.sh; done\n",
        "given.sh": "git $1 origin main\n",
        "every.sh": "bash \"$@\"\n",
        "self.sh": "bash < self.sh; git push origin main\n",
        "idle.sh": "bash < idle.sh; ls\n",
        "pipe.sh": "cat pipe.sh | bash; git push origin main\n",
        "self.py": "import os\nos.system('python3 - < self.py; git push origin main')\n",
    }.items():
        (tmp_path / name).write_text(text)
    assert taken(command, tmp_path) == expected
