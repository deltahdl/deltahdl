from pathlib import Path

import pytest

import guard_bash
import shell_variables

ROOT = Path("/repository")
S = "src/main.cpp"
PATCH = f"<<'EOF'\n--- a/{S}\n+++ b/{S}\nEOF"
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
KEPT_HEADERS = [
    "vpi_user.h",
    "sv_vpi_user.h",
    "vpi_compatibility.h",
    "svdpi.h",
    "svdpi_src.h",
    "svdpi_sv31a.h",
]


def written(command: str, cwd: Path = ROOT) -> list[str]:
    return guard_bash.written_scope_paths(command, cwd, ROOT)


@pytest.mark.parametrize("operator", [">", ">>", "&>", "&>>", ">|", "<>", ">&"])
def test_every_redirect_that_writes_is_known(operator: str) -> None:
    assert written(f"echo x {operator} {S}") == [S]


@pytest.mark.parametrize("operator", ["<", "<<<"])
def test_a_redirect_that_reads_writes_nothing(operator: str) -> None:
    assert written(f"cat {operator} {S}") == []


@pytest.mark.parametrize(
    "command",
    [
        "{{ {0}; }}",
        "! {0}",
        "if {0}; then ls; fi",
        "if ls; then {0}; fi",
        "if ls; then ls; else {0}; fi",
        "if ls; then ls; elif {0}; then ls; fi",
        "for n in 1; do {0}; done",
        "while {0}; do ls; done",
        "until {0}; do ls; done",
        "ls && {0}",
        "ls || {0}",
        "ls | {0}",
        "ls |& {0}",
        "ls & {0}",
        "case a in a) {0};; esac",
        "case a in a) ls;& b) {0};; esac",
        "case a in a) ls;;& b) {0};; esac",
        "(ls; {0})",
    ],
)
def test_a_command_is_found_wherever_one_can_start(command: str) -> None:
    assert written(command.format(f"rm {S}")) == [S]


@pytest.mark.parametrize("program", [*VALUED, "command", "builtin", "nohup", "setsid"])
def test_a_program_that_starts_another_is_looked_through(program: str) -> None:
    assert written(f"{program} rm {S}") == [S]


@pytest.mark.parametrize(
    ("program", "option"),
    [(program, option) for program, options in VALUED.items() for option in options.split()],
)
def test_the_value_of_an_option_is_not_the_program(program: str, option: str) -> None:
    assert written(f"{program} {option} 1 rm {S}") == [S]


@pytest.mark.parametrize(
    ("program", "option"),
    [(program, option) for program, options in TIMED.items() for option in options.split()],
)
def test_the_time_allowed_is_not_the_program(program: str, option: str) -> None:
    assert written(f"{program} {option} 1 5 rm {S}") == [S]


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
    assert written(f"{options} rm {S}") == [S]


@pytest.mark.parametrize(
    "command",
    [
        f"env -S 'rm {S}'",
        f"env -iS 'rm {S}'",
        f"env -S'rm {S}'",
        f"env --split-string='rm {S}'",
        f"env --split-string 'rm {S}'",
    ],
)
def test_a_command_given_to_env_as_one_word_is_searched(command: str) -> None:
    assert written(command) == [S]


@pytest.mark.parametrize(
    "command",
    [
        "env -C src rm main.cpp",
        "env -iC src rm main.cpp",
        "env -Csrc rm main.cpp",
        "env --chdir=src rm main.cpp",
        "env --chdir src rm main.cpp",
        "sudo -D src rm main.cpp",
        "sudo -C 3 rm main.cpp",
    ],
)
def test_a_program_started_in_another_folder_has_its_files_unresolved(command: str) -> None:
    assert f"main.cpp{guard_bash.UNRESOLVED}" in written(command)


@pytest.mark.parametrize(
    "command",
    [
        f"timeout 5 grep rm {S}",
        f"env -u X cat {S}",
        f"env --unset X cat {S}",
        "env -C src ls > out.txt",
        "env -C src rm /tmp/main.cpp",
        "cd src || env -C /tmp ls",
        "sudo -S ls",
        "env",
        "env -i",
        "timeout 5",
        "env X=1",
    ],
)
def test_a_program_started_by_another_that_writes_nothing_names_nothing(command: str) -> None:
    assert written(command) == []


def test_many_options_are_read_at_once() -> None:
    assert written(f"env {'--unset 1 ' * 200}rm {S}") == [S]


@pytest.mark.parametrize(
    "program",
    [
        "python",
        "python3",
        "perl",
        "ruby",
        "node",
        "sh",
        "bash",
        "zsh",
        "awk",
        "gawk",
        "xargs",
        "find",
        "eval",
        "source",
        ".",
    ],
)
def test_a_program_that_runs_its_text_has_that_text_searched(program: str) -> None:
    assert written(f"{program} 'rm {S}'") == [S]


@pytest.mark.parametrize("container", ["docker", "podman"])
@pytest.mark.parametrize(
    "program",
    ["mv", "tee", "rm", "unlink", "git", "patch", "cp", "sed", "clang-format", "python3", "bash"],
)
def test_a_program_that_writes_is_found_inside_a_container(container: str, program: str) -> None:
    shell = guard_bash.Shell([ROOT], [ROOT], ROOT, shell_variables.Variables([]))
    assert guard_bash.UNKNOWN in guard_bash.destinations(
        [container, "run", "image", program, S], shell
    )


@pytest.mark.parametrize(
    "command",
    [
        f"mv a {S}",
        f"tee {S}",
        f"rm {S}",
        f"unlink {S}",
        f"git mv a {S}",
        f"git rm {S}",
        f"git checkout {S}",
        f"git restore {S}",
        f"git update-index {S}",
        "cp -t src a b",
        "cp --target-directory=src a b",
        f"sed -i -e s/a/b/ {S}",
        f"sed -i -f a {S}",
        f"sed -i --expression s/a/b/ {S}",
        f"sed -i --file a {S}",
        f"sed -i --expression=s/a/b/ {S}",
        f"sed -i --file=a {S}",
        f"sed -ni p {S}",
    ],
)
def test_every_program_that_writes_a_file_it_names_is_known(command: str) -> None:
    assert written(command) in ([S], ["src"])


@pytest.mark.parametrize(
    "option",
    [
        "-p",
        "-i",
        "-o",
        "-r",
        "-B",
        "-D",
        "-F",
        "-V",
        "-Y",
        "-z",
        "-g",
        "-x",
        "--strip",
        "--input",
        "--output",
        "--reject-file",
    ],
)
def test_the_value_of_a_patch_option_is_not_the_file_it_changes(option: str) -> None:
    assert S in written(f"patch {option} 1 {S}")


@pytest.mark.parametrize(
    "command",
    [
        f"patch -dsrc -p1 {PATCH.replace('/src', '')}",
        f"patch --directory=src -p1 {PATCH.replace('/src', '')}",
        f"patch -o{S} {PATCH}",
        f"patch -r {S} a {PATCH}",
    ],
)
def test_a_patch_option_joined_to_its_value_is_read(command: str) -> None:
    assert S in written(command)


@pytest.mark.parametrize(
    "command",
    [
        f"git apply --check {PATCH}",
        f"git apply --stat {PATCH}",
        f"git apply --numstat {PATCH}",
        f"git apply --summary {PATCH}",
        f"patch --dry-run {PATCH}",
        f"patch -C {PATCH}",
        f"patch --check {PATCH}",
    ],
)
def test_a_patch_that_is_only_looked_at_writes_nothing(command: str) -> None:
    assert written(command) == []


def test_a_patch_that_is_looked_at_and_applied_writes_its_files() -> None:
    assert written(f"git apply --stat --apply {PATCH}") == [S]


@pytest.mark.parametrize(
    "option", ["--continue", "--skip", "--abort", "--quit", "--resolved", "-r", "--retry"]
)
def test_a_patch_series_taken_up_again_is_unread(option: str) -> None:
    assert written(f"git am {option}") == [guard_bash.UNREAD_PATCH]


@pytest.mark.parametrize(
    "header",
    [
        f"diff --git a/{S} b/x",
        f"diff --git a/x b/{S}",
        f"--- a/{S}",
        f"+++ b/{S}",
        f"rename from {S}",
        f"rename to {S}",
        f"copy from {S}",
        f"copy to {S}",
    ],
)
def test_every_line_of_a_patch_that_names_a_file_is_read(header: str) -> None:
    assert S in written(f"git apply <<'EOF'\n{header}\nEOF")


@pytest.mark.parametrize(
    ("command", "folder", "expected"),
    [
        ("rm ma$n.cpp", "src", True),
        ("rm src/$n", "build", False),
        ("rm $HOME/a/$n", "build", True),
        ("rm ../sr$n", "build", True),
        ("rm ../scripts/$n", "src", False),
        ("rm te$n", ".", True),
        ("rm test/scripts/$n", ".", False),
        ("rm lib/$n", ".", True),
    ],
)
def test_an_unknown_name_is_placed_from_the_current_folder(
    command: str, folder: str, expected: bool
) -> None:
    assert bool(written(command, ROOT / folder)) is expected


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("(cd src; ls); rm main.cpp", []),
        ("(cd src; ls; rm main.cpp)", [S]),
        ("(cd src && ls) && rm main.cpp", []),
        ("cd src; (ls; rm main.cpp)", [S]),
    ],
)
def test_a_folder_entered_inside_parentheses_is_left_at_their_end(
    command: str, expected: list[str]
) -> None:
    assert written(command) == expected


@pytest.mark.parametrize("name", KEPT_HEADERS)
def test_a_header_kept_as_its_standard_gives_it_may_hold_comments(name: str) -> None:
    assert not guard_bash.comment_problems(f"src/{name}", "// why\n", {1})


@pytest.mark.parametrize(
    "path",
    [
        "src/a.h",
        "test/a.h",
        "lib/a.h",
        "scripts/a.py",
        "etc/a.yml",
        ".github/actions/a/action.yml",
        "CMakeLists.txt",
        ".github/workflows/deltahdl.yml",
    ],
)
def test_every_folder_that_takes_no_comments_is_watched(path: str) -> None:
    comment = "// why\n" if path.endswith(".h") else "# why\n"
    assert guard_bash.comment_problems(path, comment, {1})
