from pathlib import Path

import pytest

import commit_files
import guard_bash

ROOT = Path("/repository")
TITLE = "A title"
NESTED = f"\"$(cat <<'EOF'\n{TITLE}\nEOF\n)\""
OF_GIT = ("-c", "--attr-source", "--config-env", "--git-dir", "--namespace", "--work-tree")
OF_COMMIT = (
    "author",
    "cleanup",
    "date",
    "file",
    "fixup",
    "inter-hunk-context",
    "message",
    "pathspec-from-file",
    "reedit-message",
    "reuse-message",
    "squash",
    "template",
    "trailer",
    "unified",
)
OF_ADD = ("chmod", "inter-hunk-context", "pathspec-from-file", "unified")


def call(command: str) -> commit_files.GitCall:
    return next(guard_bash.git_calls(command, ROOT, ROOT))


def read(command: str) -> tuple[set[str], list[str]]:
    asked = call(command)
    given, names = commit_files.options(asked.words, commit_files.SYNTAX[asked.name])
    return set(given), list(names)


@pytest.mark.parametrize(
    ("words", "expected"),
    [
        ("commit -a", ([], ["commit", "-a"])),
        ("-C src commit -C HEAD", (["src"], ["commit", "-C", "HEAD"])),
        ("-C src --no-pager -C ../lib add .", (["src", "../lib"], ["add", "."])),
        ("--git-dir=x commit", ([], ["commit"])),
        *((f"{option} commit add .", ([], ["add", "."])) for option in OF_GIT),
        ("--version", ([], [])),
        ("-C", ([], [])),
        ("", ([], [])),
    ],
)
def test_the_options_of_git_are_told_from_its_command(
    words: str, expected: tuple[list[str], list[str]]
) -> None:
    assert commit_files.git_parts(words.split()) == expected


@pytest.mark.parametrize(
    "command",
    [
        *(f"git commit {option} a" for option in ("-m", "-am", "-F", "-C", "-c", "-t", "-U")),
        *(f"git commit --{option} a" for option in OF_COMMIT),
        *(f"git add --{option} a" for option in OF_ADD),
        "git add -U 3",
        "git commit -ma",
        "git commit --author=a",
        "git commit --mess a",
        "git commit -m",
        "git commit --message",
        "git commit",
    ],
)
def test_the_value_of_an_option_is_no_file(command: str) -> None:
    assert not read(command)[1]


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git commit a -m b c", ["a", "c"]),
        ("git commit -m b -- a -m", ["a", "-m"]),
        ("git commit --end-of-options --all", ["--all"]),
        ("git commit -i a -o b", ["a", "b"]),
        ("git commit --include a --only b", ["a", "b"]),
        ("git commit -S a -u b", ["a", "b"]),
        ("git commit --gpg-sign a --amend b", ["a", "b"]),
        ("git add -A a -p b --force c", ["a", "b", "c"]),
        ("git add a > b", ["a"]),
        ("git add --f a", ["a"]),
        ("git add -", ["-"]),
    ],
)
def test_every_other_word_is_a_file(command: str, expected: list[str]) -> None:
    assert read(command)[1] == expected


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git commit -qam b", {"q", "all", "message"}),
        ("git commit -mab", {"message"}),
        ("git commit -Sam", {"gpg-sign"}),
        ("git commit -uall", {"untracked-files"}),
        ("git commit --untracked-files=all", {"untracked-files"}),
        ("git commit -e --patch", {"e", "patch"}),
        ("git add -Av", {"all", "v"}),
        ("git add -uv --interactive", {"update", "v", "interactive"}),
        ("git stage -eip", {"edit", "interactive", "patch"}),
    ],
)
def test_joined_letters_are_read_one_by_one(command: str, expected: set[str]) -> None:
    assert read(command)[0] == expected


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("git add --al", {"all"}),
        ("git add --upd --intera --patc", {"update", "interactive", "patch"}),
        ("git commit --mess=a --au b", {"message", "author"}),
        ("git commit --all --allow-empty --amend", {"all", "allow-empty", "amend"}),
        ("git commit --am --pat --inte", {"amend", "patch", "interactive"}),
    ],
)
def test_a_shortened_name_is_read_as_the_whole_one(command: str, expected: set[str]) -> None:
    assert read(command)[0] == expected


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        (f"git commit -m '{TITLE}'", TITLE),
        (f"git commit -am '{TITLE}'", TITLE),
        (f"git commit -am'{TITLE}'", TITLE),
        (f"git commit --all --message='{TITLE}'", TITLE),
        (f"git commit -m '{TITLE}' -m \"A \\\"body\\\" \\\\\"", f'{TITLE}\n\nA "body" \\'),
        (f"git commit -F - <<'EOF'\n{TITLE}\n\nA body\nEOF", f"{TITLE}\n\nA body\n"),
        (f"git commit -aqF - <<EOF\n{TITLE}\nEOF", f"{TITLE}\n"),
        (f"git commit --file - <<'EOF' && git push\n{TITLE}\nEOF", f"{TITLE}\n"),
        (f"git commit -m {NESTED}", NESTED),
        ("ls; bash -c 'git commit -m \"$(cat a)\"'", '"$(cat a)"'),
        ("T=title; git commit -m \"A $T\"", TITLE),
        ("git commit -m \"A $T\"", "A ${T}"),
        (f"git commit -F - <<< '{TITLE}'", TITLE),
        ("T=title; git commit -F - <<< \"A $T\"", TITLE),
        (f"F=-; git commit -F $F <<'EOF'\n{TITLE}\nEOF", f"{TITLE}\n"),
        (f"git commit -F - < a <<'EOF'\n{TITLE}\nEOF", f"{TITLE}\n"),
        ("echo a | git commit -F -", None),
        ("git commit -F - < /dev/null", None),
        ("git commit -F -", None),
        ("git commit src/main.cpp", None),
    ],
)
def test_the_message_of_a_commit_is_read_from_its_arguments(
    command: str, expected: str | None
) -> None:
    assert commit_files.message(call(command), ROOT) == expected


@pytest.mark.parametrize(
    ("trailers", "expected"),
    [
        ("--trailer 'Fixes: #12'", "Fixes: #12"),
        ("--trailer Fixes=#12", "Fixes: #12"),
        ("--trailer=Fixes:#12", "Fixes: #12"),
        ("--trail 'A = b'", "A: b"),
        ("--trailer 'Refs #12'", "Refs #12:"),
        ("--trailer 'Refs #12:'", "Refs #12:"),
        ("--trailer A:b --trailer 'C-d : e=f '", "A: b\nC-d: e=f"),
    ],
)
def test_a_trailer_is_a_line_of_the_message(trailers: str, expected: str) -> None:
    given = call(f"git commit -F - {trailers} <<'EOF'\n{TITLE}\nEOF")
    assert commit_files.message(given, ROOT) == f"{TITLE}\n\n{expected}"


@pytest.mark.parametrize(
    ("command", "option", "expected"),
    [
        ("git commit -uno -m a", "untracked-files", "no"),
        ("git commit -aSkey -m a", "gpg-sign", "key"),
        ("git commit -S -m a", "gpg-sign", ""),
        ("git commit -am a", "message", "a"),
        ("git commit -ama", "message", "a"),
    ],
)
def test_a_letter_takes_the_value_joined_to_it(command: str, option: str, expected: str) -> None:
    given, _ = commit_files.options(call(command).words, commit_files.COMMIT)
    assert given[option] == [expected]


def test_a_message_that_cannot_be_read_gains_no_trailer() -> None:
    assert commit_files.message(call("git commit --trailer 'A: b'"), ROOT) is None


@pytest.mark.parametrize(("diff", "expected"), [
    ("", set()), ("@@ -1,2 +3,2 @@\n", {3, 4}), ("@@ -1 +3 @@\n@@ -9,0 +12,0 @@\n", {3}),
])
def test_the_added_lines_are_read_from_a_diff(diff: str, expected: set[int]) -> None:
    assert commit_files.parse_added(diff) == expected
