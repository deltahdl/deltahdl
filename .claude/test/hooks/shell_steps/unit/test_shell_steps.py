import os
from pathlib import Path

import pytest

import shell_reader
import shell_steps

ROOT = Path("/repository")
S = "src/main.cpp"
VALUED = {
    "env": "-u -P -a",
    "sudo": "-u -g -h -p -R -T -U -r -t",
    "time": "-f -o",
    "nice": "-n",
    "exec": "-a",
    "caffeinate": "-t -w",
    "stdbuf": "-i -o -e",
}
TIMED = {"timeout": "-k -s", "gtimeout": "-k -s"}


def begun(command: str, cwd: Path = ROOT) -> tuple[shell_steps.Shell, list[shell_reader.Token]]:
    tokens, _ = shell_reader.attempt(command)
    return shell_steps.Shell.first(tokens, cwd, ROOT), tokens


def looked_through(command: str) -> bool:
    return ["rm", S] in shell_steps.program_readings(shell_reader.read(command))


def folders(command: str) -> set[Path | None]:
    found: set[Path | None] = set()
    for shell, _, readings in shell_steps.steps(*begun(command)):
        if any(words[:1] == ["rm"] for words in readings):
            found |= shell.command.cwds
    return found


def inside(*names: str | None) -> set[Path | None]:
    return {None if name is None else ROOT / name for name in names}


def fed(command: str, cwd: Path) -> shell_steps.Texts:
    return [at.stdin_texts() for at, _, readings in shell_steps.steps(*begun(command, cwd))
            if readings][-1]


@pytest.mark.parametrize("program", [*VALUED, "command", "builtin", "nohup", "setsid"])
def test_a_program_that_starts_another_is_looked_through(program: str) -> None:
    assert looked_through(f"{program} rm {S}")


@pytest.mark.parametrize(
    ("program", "option"),
    [(program, option) for program, options in VALUED.items() for option in options.split()],
)
def test_the_value_of_an_option_is_not_the_program(program: str, option: str) -> None:
    assert looked_through(f"{program} {option} 1 rm {S}")


@pytest.mark.parametrize(
    ("program", "option"),
    [(program, option) for program, options in TIMED.items() for option in options.split()],
)
def test_the_time_allowed_is_not_the_program(program: str, option: str) -> None:
    assert looked_through(f"{program} {option} 1 5 rm {S}")


@pytest.mark.parametrize(
    "options",
    [
        "env --unset 1",
        "env --unset=1",
        "env -iu 1",
        "env -iu1",
        "env -",
        "env --",
        "env --ignore-environment",
        "env --unset 1 X=1 -i",
        "env -i sudo --user 1",
        "sudo --user 1",
        "sudo -nu 1",
        "sudo -n",
        "nice --adjustment 5",
        "nice --adjustment=5",
        "nice -5",
        "stdbuf --output L",
        "stdbuf -oL",
        "timeout --signal KILL 5",
        "timeout --kill-after 3 5",
        "timeout --signal=KILL 5",
        "timeout --foreground 5",
        "timeout -k3 5",
    ],
)
def test_an_option_is_read_however_it_is_spelled(options: str) -> None:
    assert looked_through(f"{options} rm {S}")


def test_many_options_are_read_at_once() -> None:
    assert looked_through(f"env {'--unset 1 ' * 200}rm {S}")


@pytest.mark.parametrize(
    "command", ["env -S 'rm a'", "env -iS 'rm a'", "env --split-string 'rm a'"]
)
def test_a_command_given_to_env_as_one_word_is_unknown(command: str) -> None:
    assert [shell_steps.UNKNOWN] in shell_steps.program_readings(shell_reader.read(command))


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("rm a", inside("")),
        ("cd src; rm a", inside("", "src")),
        ("cd src && rm a", inside("src")),
        ("cd src || rm a", inside("")),
        ("! cd src && rm a", inside("", "src")),
        ("cd && rm a", {Path.home()}),
        ("cd '' && rm a", inside("")),
        ("cd src && cd - && rm a", inside("", "src")),
        ("cd src && popd && rm a", inside("", "src")),
        ("pushd src && pushd +1 && rm a", inside("", "src")),
        ("cd ~nosuchuser && rm a", inside("~nosuchuser")),
        ("cd $D && rm a", inside(None)),
        ("cd $D && cd src && rm a", inside(None)),
        ("cd $D && cd /tmp && rm a", {Path("/tmp")}),
        ("D=src; cd \"$D\" && rm a", inside("", "src")),
        ("D=src; cd $D && rm a", inside("src") | {Path.home()}),
        ("source x && rm a", inside("", None)),
        ("env -C src rm a", inside(None)),
        ("(cd src); rm a", inside("")),
        ("(cd src && rm a)", inside("src")),
        (") rm a", inside("")),
        ("cd src && echo $(rm a)", inside("src")),
    ],
)
def test_a_program_runs_where_the_commands_before_it_lead(
    command: str, expected: set[Path | None]
) -> None:
    assert folders(command) == expected


def test_the_files_a_redirect_writes_are_given_apart_from_the_words() -> None:
    assert [targets for _, targets, _ in shell_steps.steps(*begun("rm a > b; ls"))] == [
        ["b"], [], [], []
    ]


def test_every_program_of_a_command_is_named_with_what_it_reads_and_writes() -> None:
    calls = shell_steps.program_calls(shell_reader.read("rm $(cat a) > b; tee c < d;"))
    assert list(calls) == [
        (["cat", "a"], [], []), (["rm", "$()"], ["b"], []), (["tee", "c"], [], [("<", "d")])
    ]


def test_the_words_of_every_program_are_given_alone() -> None:
    words = shell_steps.program_words(shell_reader.read("rm a > b; ls"))
    assert list(words) == [["rm", "a"], ["ls"]]


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("cat <<'EOF'\na\nEOF", [["a\n"]]),
        ("cat <<EOF\n$(ls)\nEOF", [None]),
        ("cat <<< a", [["a"]]),
        ("cat <<< $A", [None]),
        ("cat < notes.md", [["Noted."]]),
        ("cat < none.md", [None]),
        ("cd $D && cat < notes.md", [None]),
        ("cd $D && cat < {folder}/notes.md", [["Noted."]]),
        ("cat", []),
    ],
)
def test_what_a_program_is_fed_is_read_where_it_can_be(
    tmp_path: Path, command: str, expected: shell_steps.Texts
) -> None:
    (tmp_path / "notes.md").write_text("Noted.")
    assert fed(command.replace("{folder}", str(tmp_path)), tmp_path) == expected


@pytest.mark.parametrize(
    ("folder", "expected"),
    [(".", True), ("docs", True), ("../WORK/docs", True), ("..", False), (None, False)],
)
def test_a_folder_is_held_by_the_repository_or_not(
    other_case: Path, folder: str | None, expected: bool
) -> None:
    shell = shell_steps.Shell.first([], other_case, other_case)
    path = None if folder is None else Path(os.path.normpath(other_case / folder))
    assert shell.holds(path) is expected


@pytest.mark.parametrize(("command", "text", "expected"), [
    ("D=a; rm b", "${D}/c", [("/c", ROOT), ("a/c", ROOT)]),
    ("D=a; rm b", "${D}", [("a", ROOT)]),
    ("cd docs && rm b", "c", [("c", ROOT / "docs")]),
])
def test_a_text_is_meant_in_each_folder_and_reading(
    command: str, text: str, expected: list[tuple[str, Path]]
) -> None:
    said = [shell.meant(text) for shell, _, readings in shell_steps.steps(*begun(command))
            if readings]
    assert said[-1] == expected


@pytest.mark.parametrize("command", ["ls | rm a", "ls $(rm a)"])
def test_the_files_a_command_wrote_are_known_to_what_follows(command: str) -> None:
    shell, tokens = begun(command)
    known = shell.command.files
    assert all(at.command.files is known for at, _, _ in shell_steps.steps(shell, tokens))


def test_a_command_before_a_pipe_is_gone_back_to_where_it_ran() -> None:
    last = [at for at, _, _ in shell_steps.steps(*begun("cd a && ls b | cat"))][-1]
    before = last.at(last.command.piped[0])
    assert ([*before.command.words], before.command.cwds) == (["ls", "b"], {ROOT / "a"})


def test_a_text_that_is_being_read_is_left_out_and_each_other_kept_once() -> None:
    shell, _ = begun("")
    shell.command = shell_steps.Running(set(), files=shell_steps.Files(begun=frozenset(["a"])))
    assert shell.fresh(["b", "a", "c", "b"]) == ["b", "c"]
