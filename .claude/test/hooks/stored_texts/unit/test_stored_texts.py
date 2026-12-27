import pytest

import stored_texts

S = "rm src/main.cpp"
RUN = "python3 a.py"


def kept(command: str) -> bool:
    return S in stored_texts.beside_stored(command)


def text(start: str, end: str = "") -> str:
    return f"{start} <<'E'\n{S}\nE\n{end}"


@pytest.mark.parametrize("command", [
    text("cat > /tmp/n.md", RUN),
    text("cat >> /tmp/n.md", RUN),
    text("cat 1> /tmp/n.md", RUN),
    text("cat &> /tmp/n.md", RUN),
    text("cat > /tmp/n.md 2> /tmp/log", RUN),
    text("X=1 cat > /tmp/n.md", RUN),
    f"echo '{S}' > /tmp/n.md; {RUN}",
    f"printf '%s\\n' '{S}' > /tmp/n.md; {RUN}",
    f"echo a | cat - <<'E' > /tmp/n.md\n{S}\nE\n{RUN}",
    text("D=/tmp; cat > $D/n.md", RUN),
    text(f"{RUN}\ncat > /tmp/n.md"),
    text("for n in 1 2; do cat > /tmp/n.md", f"{RUN}; done"),
    text("if true; then cat > /tmp/n.md", f"{RUN}; fi"),
    text("cat > /tmp/n.md", f"wc -l /tmp/n.md; rm /tmp/n.md; {RUN}"),
    text("cat > /tmp/n.md", f"git commit -F /tmp/n.md; {RUN}"),
    text("cat > /tmp/n.md", f"gh issue create --body-file /tmp/n.md; {RUN}"),
    text("cat > /tmp/n.md", f"echo \"$(cat /tmp/n.md)\"; {RUN}"),
    text("cat > /tmp/n.md", f"{RUN} /tmp/other.md"),
    text("cat > /tmp/n.md", "for f in b.py c.py; do python3 $S/a.py; done"),
])
def test_a_text_that_only_goes_into_a_file_is_left_out(command: str) -> None:
    assert not kept(command)


@pytest.mark.parametrize("command", [
    text("cat > /tmp/n.sh", "bash /tmp/n.sh"),
    text("cat > /tmp/n.sh", "/tmp/n.sh"),
    text("cat > /tmp/n.sh", "cd /tmp && bash n.sh"),
    text("cat > /tmp/n.sh", ". /tmp/n.sh"),
    text("cat > /tmp/n.sh", "bash < /tmp/n.sh"),
    text("cat > /tmp/n.sh", "cat /tmp/n.sh | bash"),
    text("cat > /tmp/n.sh", "cat /tmp/n.sh > /tmp/o; bash /tmp/o"),
    text("cat > /tmp/n.sh", "cp /tmp/n.sh /tmp/o; bash /tmp/o"),
    text("cat > /tmp/n.sh", "bash -c \"$(cat /tmp/n.sh)\""),
    text("cat > /tmp/n.sh", "bash <<'F'\nbash /tmp/n.sh\nF"),
    text("cat > /tmp/n.sh", "bash /tmp/*.sh"),
    text("cat > /tmp/n.sh", "for f in $(ls); do bash $f; done"),
    text("cat > /tmp/n.sh", "python3 -m pytest /tmp"),
    text("cat > n.sh", "python3 -m pytest ."),
    text("D=/tmp; cat > $D/n.sh", "bash $D/n.sh"),
    text("bash /tmp/n.sh\ncat > /tmp/n.sh"),
])
def test_a_text_that_goes_into_a_file_the_command_may_run_is_kept(command: str) -> None:
    assert kept(command)


@pytest.mark.parametrize("command", [
    text("bash", RUN),
    text("cat | bash", RUN),
    text("tee /tmp/n.md", RUN),
    text("cat", RUN),
    text("cat 2> /tmp/n.md", RUN),
    text("cat > $1", RUN),
    text("sort > /tmp/n.md", RUN),
    text("cat > >(bash)", RUN),
    text("> /tmp/n.md", RUN),
    f"{{ echo '{S}'; }} | bash",
    f"echo \"$({S})\" > /tmp/n.md; {RUN}",
    f"echo \"${{X:={S}}}\" > /tmp/n.md; {RUN}",
    f"printf -v X '{S}' > /tmp/n.md; bash -c \"$X\"",
    text("exec > /tmp/o; cat > /tmp/n.md", RUN),
    text("alias cat=bash; cat > /tmp/n.md", RUN),
    text("function cat { bash; }; cat > /tmp/n.md", RUN),
    text("cat () { bash; }; cat > /tmp/n.md", RUN),
    f"cat > /tmp/n.md <<'E'\n{S}\n",
])
def test_a_text_that_may_go_elsewhere_is_kept(command: str) -> None:
    assert kept(command)


@pytest.mark.parametrize("command", [
    f"git commit -m '{S}'; {RUN}",
    f"git -C /tmp commit -m '{S}'; {RUN}",
    f"for n in 1; do git commit -m '{S}'; done; {RUN}",
    text("git commit -F -", RUN),
    f"echo '{S}' | git commit -F -; {RUN}",
    f"git commit -m \"$(cat <<'E'\n{S}\nE\n)\"; {RUN}",
    f"git tag -a v1 -m '{S}'; {RUN}",
    text("gh issue create --body-file -", RUN),
    f"gh pr create --body '{S}'; {RUN}",
])
def test_a_message_is_left_out(command: str) -> None:
    assert not kept(command)


@pytest.mark.parametrize("command", [
    f"git commit -m \"$({S})\"; {RUN}",
    f"git -c alias.x='!{S}' x; {RUN}",
    f"git; bash -c '{S}'",
    f"gh alias set x '!{S}'; {RUN}",
    f"git commit -m a | bash -c '{S}'",
])
def test_what_a_command_beside_a_message_runs_is_kept(command: str) -> None:
    assert kept(command)


def test_what_is_left_keeps_its_place() -> None:
    assert stored_texts.beside_stored("git commit -m 'a b'; rm c") == f"{' ' * 19}; rm c"


@pytest.mark.parametrize(("script", "expected"), [
    ("import os\nos.system('bash /tmp/n.sh')\n", True),
    ("import os\nos.system(f'bash {folder}/n.sh')\n", True),
    ("print('n.md')\n", False),
])
def test_a_text_whose_file_a_script_names_is_kept(script: str, expected: bool) -> None:
    command = text("cat > /tmp/n.sh", RUN)
    assert (S in stored_texts.beside_stored(command, [script])) == expected
