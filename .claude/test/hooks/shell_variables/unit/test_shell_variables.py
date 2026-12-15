import pytest

import shell_reader
import shell_variables


def expanded(command: str, text: str) -> set[str]:
    return shell_variables.Variables(shell_reader.read(command)).expanded(text)


@pytest.mark.parametrize(("command", "text", "expected"), [
    ("D=src", "${D}/a", {"src/a", "/a"}),
    ("D='src'", "${D}/a", {"src/a", "/a"}),
    ("export D=src", "${D}/a", {"src/a", "/a"}),
    ("if true; then D=src; fi", "${D}/a", {"src/a", "/a"}),
    ("echo $(D=src; ls)", "${D}/a", {"src/a", "/a"}),
    ("D=src; D=src", "${D}/a", {"src/a", "/a"}),
    ("B=/x; D=$B/y", "${D}/a", {"/x/y/a", "/a"}),
    ("D=src; D=$D ls", "${D}/a", {"src/a", "/a"}),
    ("D=src; read x < $D/in", "${D}/a", {"src/a", "/a"}),
    ("D=src", "b/a", {"b/a"}),
])
def test_a_variable_set_to_one_plain_value_is_looked_up(
    command: str, text: str, expected: set[str]
) -> None:
    assert expanded(command, text) == expected


@pytest.mark.parametrize(
    "command",
    [
        "ls",
        "D=src; D=away",
        "D='a b'",
        "D='*.cpp'",
        "D=$(ls)",
        "D=$1",
        "D=$E",
        "D=a; D+=b",
        "D=(a b)",
        "D=a; D[0]=b",
        "D=a; for D in b c; do ls; done",
        "D=a; select D in b c; do ls; done",
        "D=a; select D; do ls; done",
        "D=a; read -r D",
        "D=a; unset D",
        "D=a; printf -v D b",
        "D=a; printf -vD b",
        "D=a; echo ${D:=b}",
        "D=a; eval ls",
        "D=a; source x",
        "D=a; if . x; then ls; fi",
        "D=a; X=1 source x",
        "D=$E; E=$D",
        "D=$D",
    ],
)
def test_any_other_variable_stays_unknown(command: str) -> None:
    assert expanded(command, "${D}/a") == {"${D}/a"}


@pytest.mark.parametrize("command", ["D=src; printf 'a'", "D=src; printf", "D=src; echo source"])
def test_a_program_that_sets_no_variable_changes_nothing(command: str) -> None:
    assert expanded(command, "${D}/a") == {"src/a", "/a"}


def test_a_known_variable_beside_an_unknown_one_is_still_filled_in() -> None:
    assert expanded("D=src", "${D}/${n}.cpp") == {"src/${n}.cpp"}
