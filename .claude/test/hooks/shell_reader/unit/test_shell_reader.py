import pytest

import shell_reader


def words(command: str) -> list[str]:
    return [str(token) for token in shell_reader.read(command)]


def nested(command: str) -> list[list[str]]:
    return [
        [str(word) for word in inner]
        for token in shell_reader.read(command)
        for inner in token.nested
    ]


@pytest.mark.parametrize(("command", "expected"), [
    ("cat a b", ["cat", "a", "b"]),
    ("cat\ta\r", ["cat", "a"]),
    ("", []),
    ("echo 'a b'", ["echo", "a b"]),
    ('echo "a b"', ["echo", "a b"]),
    ("echo a\\ b", ["echo", "a b"]),
    ("echo a\\\nb", ["echo", "ab"]),
    ("echo a \\\n b", ["echo", "a", "b"]),
    ("r'm' x", ["rm", "x"]),
    ('echo "a\\"b"', ["echo", 'a"b']),
    ('echo "a\\\nb"', ["echo", "ab"]),
    ('echo "a\\nb"', ["echo", "a\\nb"]),
    ("echo $'a\\tb'", ["echo", "a\tb"]),
    ("echo $'it\\'s'", ["echo", "it's"]),
    ('echo $"a b"', ["echo", "a b"]),
])
def test_words_are_split_as_the_shell_splits_them(command: str, expected: list[str]) -> None:
    assert words(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("echo a # rm b", ["echo", "a"]),
    ("echo a # rm b\nls", ["echo", "a", ";", "ls"]),
    ("echo a#b", ["echo", "a#b"]),
    ("echo ${x#y}; ls", ["echo", "${x#y}", ";", "ls"]),
    ("echo $#; ls", ["echo", "$#", ";", "ls"]),
])
def test_a_comment_starts_only_at_a_hash_that_starts_a_word(
    command: str, expected: list[str]
) -> None:
    assert words(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("a && b || c", ["a", "&&", "b", "||", "c"]),
    ("a | b & c", ["a", "|", "b", "&", "c"]),
    ("(a; b)", ["(", "a", ";", "b", ")"]),
    ("a > f", ["a", ">", "f"]),
    ("a 2> f", ["a", ">", "f"]),
    ("a &> f", ["a", "&>", "f"]),
    ("a 2>&1", ["a"]),
    ("a >& f", ["a", ">", "f"]),
    ("a <& f", ["a", "<", "f"]),
    ("a '>' f", ["a", ">", "f"]),
])
def test_operators_stand_alone(command: str, expected: list[str]) -> None:
    assert words(command) == expected


def test_a_quoted_symbol_is_a_word_and_not_an_operator() -> None:
    assert not isinstance(shell_reader.read("grep '>' f")[1], shell_reader.Operator)


@pytest.mark.parametrize(("command", "expected"), [
    ("echo $D", "${D}"),
    ("echo ${D}", "${D}"),
    ('echo "$D"_x', "${D}_x"),
    ("echo ${D:-x}", "${D:-x}"),
    ("echo ${D:-'a b'}", "${D:-'a b'}"),
    ('echo ${D:-"a b"}', '${D:-"a b"}'),
    ("echo \"${D:-'}\"", "${D:-'}"),
    ("echo ${D:-\\}}", "${D:-\\}}"),
    ("echo '$D'", "$D"),
    ("echo $1", "$1"),
    ("echo $(date)", "$()"),
    ("echo `date`", "$()"),
    ("echo $((1 + 2))", "$()"),
    ("cat <(date)", "/dev/fd/63"),
])
def test_an_expansion_keeps_a_mark_of_what_it_was(command: str, expected: str) -> None:
    assert words(command)[1] == expected


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("echo $(rm x)", [["rm", "x"]]),
        ('echo "$(rm x)"', [["rm", "x"]]),
        ("echo `rm x`", [["rm", "x"]]),
        ('echo "`rm \\"x\\"`"', [["rm", "x"]]),
        ("echo `echo \\\\a`", [["echo", "a"]]),
        ("echo `echo \\a`", [["echo", "a"]]),
        ("cat <(rm x)", [["rm", "x"]]),
        ("echo ${y:-$(rm x)}", [["rm", "x"]]),
        ("echo $((1 + $(rm x)))", [["rm", "x"]]),
        ("((y = $(rm x)))", [["rm", "x"]]),
        ("echo $( (rm x) )", [["(", "rm", "x", ")"]]),
        ("echo $((rm x); ls)", [["(", "rm", "x", ")", ";", "ls"]]),
        (
            "echo $(case a in a) rm x;; esac)",
            [["case", "a", "in", "a", ";", "rm", "x", ";;", "esac"]],
        ),
        ("cat <<EOF\n$(rm x) \\$(ls)\nEOF", [["rm", "x"]]),
        (
            "echo $( (case a in a) rm x;; esac) )",
            [["(", "case", "a", "in", "a", ";", "rm", "x", ";;", "esac", ")"]],
        ),
        ("cat <<'EOF'\n$(rm x)\nEOF", []),
        ("cat <<EOF\n\\$$(rm x)\nEOF", [["rm", "x"]]),
        (
            "echo $(case a in a) ls;; b) rm x;; esac)",
            [["case", "a", "in", "a", ";", "ls", ";;", "b", ";", "rm", "x", ";;", "esac"]],
        ),
        ("echo '$(rm x)'", []),
    ],
)
def test_a_nested_command_is_read_as_words_too(command: str, expected: list[list[str]]) -> None:
    assert nested(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("((1 < 2)); ls", ["((", ";", "ls"]),
    ("(((1) + '2' + \"3\" \\+ 4)); ls", ["((", ";", "ls"]),
    ("((ls); pwd)", ["(", "(", "ls", ")", ";", "pwd", ")"]),
    ("((ls)", ["(", "(", "ls", ")"]),
])
def test_double_parentheses_are_arithmetic_only_when_they_close_together(
    command: str, expected: list[str]
) -> None:
    assert words(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("cat <<EOF\na\nb\nEOF\nls", "a\nb\n"),
    ("cat <<-EOF\n\ta\n\tEOF\nls", "\ta\n"),
    ("echo $(cat <<EOF\na\nEOF)", "a\n"),
])
def test_a_heredoc_keeps_its_body(command: str, expected: str) -> None:
    tokens = shell_reader.read(command)
    inner = tokens[1].nested[0] if tokens[1].nested else tokens
    assert inner[2].body == expected


@pytest.mark.parametrize(
    "command",
    [
        "echo 'a",
        'echo "a',
        "echo $'a",
        "echo $(ls",
        "echo `ls",
        "echo ${D",
        "echo a\\",
        "echo ${ ls; }",
        "cat <<EOF\na",
        "echo $(cat <<EOF)",
        "echo $((1 + 2",
    ],
)
def test_a_command_that_never_closes_is_an_error(command: str) -> None:
    with pytest.raises(ValueError):
        shell_reader.read(command)


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("rm x; echo a", (["rm", "x", ";", "echo", "a"], "")),
        ("rm x; echo 'a", (["rm", "x", ";", "echo"], "a single quote never closes")),
    ],
)
def test_an_attempt_keeps_the_words_before_an_error(
    command: str, expected: tuple[list[str], str]
) -> None:
    assert shell_reader.attempt(command) == expected


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("cd ''", True),
        ('cd ""', True),
        ("cd $'a'", True),
        ('cd $"a"', True),
        ("cd a'b'", True),
        ("cd a", False),
        ("cd $D", False),
    ],
)
def test_a_word_knows_whether_any_of_it_was_quoted(command: str, expected: bool) -> None:
    assert shell_reader.read(command)[1].quoted is expected


def test_a_token_knows_where_it_stands() -> None:
    command = "a 'b c' 2>d <<E\nE"
    assert [command[slice(*token.span)] for token in shell_reader.read(command)] == [
        "a",
        "'b c'",
        "2>",
        "d",
        "<<E",
        "<<E",
        "",
    ]


def test_items_are_the_commands_and_the_separators_between_them() -> None:
    assert list(shell_reader.items(shell_reader.read("a b; c"))) == [["a", "b"], ";", ["c"]]


def test_redirects_are_told_from_arguments() -> None:
    assert shell_reader.split_redirects(shell_reader.read("a b > c < d")) == (
        ["a", "b"],
        ["c"],
        [("<", "d")],
    )


def test_a_redirect_with_no_file_after_it_names_an_empty_one() -> None:
    assert shell_reader.split_redirects(shell_reader.read("a >")) == (["a"], [""], [])


@pytest.mark.parametrize("command", ["cat <<'E'\na b\nE\nls", "echo \"$(cat <<'E'\na b\nE\n)\""])
def test_a_heredoc_says_where_its_body_stands(command: str) -> None:
    tokens = shell_reader.read(command)
    inner = [*tokens, *(token for word in tokens for part in word.nested for token in part)]
    start, end = max(token.body_span for token in inner)
    assert command[start:end] == "a b\nE\n"
