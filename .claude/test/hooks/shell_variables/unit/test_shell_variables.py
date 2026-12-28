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


@pytest.mark.parametrize(("text", "expected"), [
    ("$0", "x"),
    ("$1/b", "a/b"),
    ("${1}/b", "a/b"),
    ("$2", ""),
    ("$x", "$x"),
])
def test_an_argument_is_looked_up_by_its_place(text: str, expected: str) -> None:
    variables = shell_variables.Variables([])
    variables.args = ["x", "a"]
    assert variables.filled(text) == expected


@pytest.mark.parametrize(("text", "expected"), [("${D}/a", "$/a"), ("${E}/a", "${E}/a")])
def test_a_variable_of_its_own_is_told_from_one_it_was_given(text: str, expected: str) -> None:
    assert shell_variables.Variables(shell_reader.read("D=$(ls)")).own(text) == expected


def written_out(command: str, *words: str) -> list[list[str]]:
    variables = shell_variables.Variables(shell_reader.read(command))
    return [[*each] for each in variables.written_out([shell_reader.Token(word) for word in words])]


@pytest.mark.parametrize(("command", "expected"), [
    ("ls", [["${p}", "${p}.sv"]]),
    ("for p in a b; do ls; done", [["a", "a.sv"], ["b", "b.sv"]]),
    ("p=c; for p in a; do ls; done", [["a", "a.sv"], ["c", "c.sv"]]),
    ("p=a", [["a", "a.sv"]]),
    ("for p in; do ls; done", [["${p}", "${p}.sv"]]),
    ("for p in a $x; do ls; done", [["${p}", "${p}.sv"]]),
    ("select p in a b; do ls; done", [["${p}", "${p}.sv"]]),
])
def test_a_command_is_written_out_once_for_each_value_of_its_program(
    command: str, expected: list[list[str]]
) -> None:
    assert written_out(command, "${p}", "${p}.sv") == expected


def test_two_loops_are_written_out_in_every_pair_of_their_values() -> None:
    command = "for a in x y; do for b in 1 2; do ls; done; done"
    assert written_out(command, "${a}${b}") == [["x1"], ["x2"], ["y1"], ["y2"]]


def test_a_variable_only_a_later_word_holds_is_left_as_it_stands() -> None:
    assert written_out("for p in a b; do ls; done", "ls", "${p}") == [["ls", "${p}"]]


def ways(command: str, *words: str) -> list[list[str]]:
    variables = shell_variables.Variables(shell_reader.read(command))
    return [[*each] for each in variables.ways([shell_reader.Token(word) for word in words])]


@pytest.mark.parametrize(("command", "expected"), [
    ("ls", [["ls", "${p}"]]),
    ("for p in a b; do ls; done", [["ls", "${p}"], ["ls", "a"], ["ls", "b"]]),
    ("for p in $x; do ls; done", [["ls", "${p}"]]),
    ("for p in a $x *; do ls; done", [["ls", "${p}"], ["ls", "a"]]),
    ("for p in 'a b' c; do ls; done", [["ls", "${p}"], ["ls", "c"]]),
    ("D=x; for p in $D/a; do ls; done", [["ls", "${p}"], ["ls", "x/a"]]),
    ("for p in a; do source p; done", [["ls", "${p}"], ["ls", "a"]]),
    ("p=a", [["ls", "${p}"]]),
    ("p=a; p=b", [["ls", "${p}"], ["ls", "a"], ["ls", "b"]]),
])
def test_the_ways_of_a_command_are_itself_and_each_value_of_its_words(
    command: str, expected: list[list[str]]
) -> None:
    assert ways(command, "ls", "${p}") == expected


@pytest.mark.parametrize(("count", "expected"), [(1000, 1000), (1001, 1)])
def test_a_command_with_more_ways_than_the_most_is_left_as_it_stands(
    count: int, expected: int
) -> None:
    values = " ".join(map(str, range(count)))
    assert len(written_out(f"for p in {values}; do ls; done", "${p}")) == expected


def test_a_loop_leaves_its_variable_unknown_to_every_other_reader() -> None:
    assert expanded("for D in a; do ls; done", "${D}/a") == {"${D}/a"}


@pytest.mark.parametrize(("text", "expected"), [
    ("ls $1", ["ls b"]),
    ("ls $0 ${1} $2", ["ls a b c d"]),
    ("ls $3", ["ls "]),
    ("ls $@", ["ls b c d"]),
    ("ls $*", ["ls b c d"]),
    ("ls ${@}", ["ls b c d"]),
    ("ls \"$@\"", ["ls b 'c d'"]),
    ("ls \"$*\"", ["ls \"b c d\""]),
    ("for f; do ls $f; done", ["for f in b 'c d'; do ls $f; done"]),
    ("for f\ndo ls $f; done", ["for f in b 'c d'\ndo ls $f; done"]),
    ("for f in e; do ls $f $1; done", ["for f in e; do ls $f b; done"]),
    ("shift; ls $1", ["shift; ls b", "shift; ls c d"]),
    ("shift; ls $0 \"$@\"", ["shift; ls a b 'c d'", "shift; ls a 'c d'"]),
    ("ls $b", []),
    ("ls", []),
])
def test_the_words_a_text_is_given_are_put_in(text: str, expected: list[str]) -> None:
    assert shell_variables.with_words(text, ["a", "b", "c d"]) == expected


@pytest.mark.parametrize(("args", "expected"), [([], []), (["a"], ["shift; ls "])])
def test_a_text_given_no_words_is_left_or_loses_them(args: list[str], expected: list[str]) -> None:
    assert shell_variables.with_words("shift; ls $1", args) == expected
