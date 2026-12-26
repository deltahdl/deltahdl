import pytest

import shell_looks

S = "src/main.cpp"
SCRIPT = "python3 - <<'EOF'\nopen('/tmp/a', 'w').write('x')\nEOF"


@pytest.mark.parametrize(
    "program",
    [
        "cat",
        "cmp",
        "cut",
        "diff",
        "echo",
        "egrep",
        "fgrep",
        "grep",
        "head",
        "ls",
        "nl",
        "rg",
        "stat",
        "tail",
        "tr",
        "wc",
        "git blame",
        "git diff",
        "git grep",
        "git log",
        "git ls-files",
        "git show",
        "git status",
        "gh issue edit 1 --title",
        "sed -n 1,20p",
        "sed -n '5p;10,$p'",
    ],
)
def test_a_program_that_only_looks_is_left_out(program: str) -> None:
    assert S not in shell_looks.beside_looks(f"{program} {S}; {SCRIPT}")


@pytest.mark.parametrize(
    "look",
    [
        f"gh issue edit 1 --title '2 sides of {S}' --body-file $D/a.md",
        f"grep x {S} | head -5",
        f"grep x {S} |& head -5",
        f"grep x {S} 2>&1 | tail",
        f"grep x {S} 2>/dev/null",
        f"grep 'x$' {S}",
        f"grep for {S}",
        f"cat < {S}",
        f"ls && cat {S}",
        f"cat {S} & ls",
        f"rm a; cat {S}",
        f"LC_ALL=C grep x {S}",
        f"/bin/cat {S}",
        f"/usr/bin/grep x {S}",
        f"/usr/local/bin/rg x {S}",
        f"A=1 B=2 /opt/homebrew/bin/rg x {S}",
        f"git restore --staged {S}",
        f"git rm -n {S} | head -5",
        f"/usr/bin/git mv -n {S} a",
    ],
)
def test_a_look_is_left_out_wherever_it_stands(look: str) -> None:
    assert S not in shell_looks.beside_looks(f"{look}; {SCRIPT}")


@pytest.mark.parametrize(
    "command",
    [
        f"rm {S}",
        f"A=1 rm {S}",
        f"/bin/rm {S}",
        f"./grep x {S}",
        f"/tmp/bin/grep x {S}",
        f"git add {S}",
        f"git diff --output={S}",
        f"git restore {S}",
        f"git restore --staged $F {S}",
        f"git rm {S}",
        f"git mv {S} a",
        f"gh run download 1 -n {S}",
        f"sed {S}",
        f"sed -n {S}",
        f"sed -i s/a/b/ {S}",
        f"sed -n 1p -i {S}",
        f"sed -n 's/a/b/w c' {S}",
    ],
)
def test_a_command_that_may_do_more_than_look_is_kept(command: str) -> None:
    assert S in shell_looks.beside_looks(f"{command}; {SCRIPT}")


@pytest.mark.parametrize(
    ("value", "expected"),
    [("a.txt", True), ("", True), ("-W", False), ("--worktree", False), ("{-W,a.txt}", False)],
)
def test_a_variable_that_holds_an_option_is_not_taken_for_a_file(
    value: str, expected: bool
) -> None:
    known = {"${F}": value}
    left = shell_looks.git_leaves_files("restore", ["-S", "${F}"], lambda word: known[word])
    assert left is expected


@pytest.mark.parametrize(
    "command",
    [
        f"F={S}",
        f"F={S} cat a",
        f"export F={S}",
        f"echo ${{F:={S}}}",
        f"echo ${{F={S}}}",
        f"echo {S}; rm $_",
        f"echo {S}; rm ${{_}}",
        f"echo {S} > /tmp/list",
        f"echo {S} | xargs rm",
        f"echo {S} |& xargs rm",
        f"cat {S} | tee /tmp/list",
        f"cat <<'EOF'\n{S}\nEOF",
    ],
)
def test_a_name_a_later_command_can_be_given_is_kept(command: str) -> None:
    assert S in shell_looks.beside_looks(f"{command}\n{SCRIPT}")


@pytest.mark.parametrize(
    "command",
    [
        f"echo $(rm {S})",
        f"echo `rm {S}`",
        f"cat <(rm {S})",
        f"cat <<EOF\n$(rm {S})\nEOF",
    ],
)
def test_a_command_run_inside_a_look_is_kept(command: str) -> None:
    assert S in shell_looks.beside_looks(command)


@pytest.mark.parametrize(
    "command",
    [
        f"{{ echo {S}; }} > /tmp/list",
        f"(echo {S}) > /tmp/list",
        f"! echo {S}",
        f"if ls; then echo {S}; fi > /tmp/list",
        f"for n in 1; do echo {S}; done > /tmp/list",
        f"select n in 1; do echo {S}; done > /tmp/list",
        f"while echo {S}; do ls; done > /tmp/list",
        f"case a in a) echo {S};; esac > /tmp/list",
        f"exec > /tmp/list; echo {S}",
        f"alias cat=rm; cat {S}",
        f"cat () {{ rm $1; }}; cat {S}",
        f"function cat {{ rm $1; }}; cat {S}",
    ],
)
def test_nothing_is_left_out_where_a_look_may_be_more(command: str) -> None:
    assert shell_looks.beside_looks(command) == command


def test_a_command_that_cannot_be_read_is_kept_whole() -> None:
    assert shell_looks.beside_looks(f"cat {S}; echo 'a") == f"cat {S}; echo 'a"


def test_what_is_left_keeps_its_place() -> None:
    assert shell_looks.beside_looks("cat a 2>/dev/null; rm b") == f"{' ' * 17}; rm b"
