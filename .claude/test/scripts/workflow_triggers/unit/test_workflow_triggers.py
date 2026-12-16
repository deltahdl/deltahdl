from typing import Any

import pytest

import workflow_triggers

NAMED = (
    "name: 'a name'\non:\n  push:\n    branches:\n      - main\n    paths:\n      - src/**\n      -"
    ' "**/*.md"\n  workflow_dispatch:\n'
)


@pytest.mark.parametrize(
    ("lines", "expected"),
    [
        ([], {}),
        (
            ["a: 1", "b:", "  c: 2", "  d:", "    - e"],
            {"a": ("1", []), "b": ("", ["  c: 2", "  d:", "    - e"])},
        ),
        (["---", "# a comment", "", "  # another", "'a': b: c"], {"a": ("b: c", [])}),
        (["  a:", "    b:", "  c:"], {"a": ("", ["    b:"]), "c": ("", [])}),
    ],
)
def test_the_keys_of_a_block_are_read_with_what_stands_under_each(
    lines: list[str], expected: dict[str, Any]
) -> None:
    assert workflow_triggers.mapping(lines) == expected


def test_a_line_that_is_no_key_raises() -> None:
    with pytest.raises(RuntimeError, match="^the line '- a' is not a key"):
        workflow_triggers.mapping(["- a"])


def test_the_patterns_of_a_list_are_read_without_their_quotes() -> None:
    assert workflow_triggers.patterns(("", ["  - src/**", "  - 'a.md'", '  - "b"']), "paths") == [
        "src/**",
        "a.md",
        "b",
    ]


@pytest.mark.parametrize(
    ("entry", "message"),
    [
        (("[main]", []), r"its push paths are written inline \(\[main\]\)"),
        (("", ["  a: b"]), "its push paths hold 'a: b', which is not a list item"),
        (("", ["  - a?"]), r"its push paths hold a\?, a form judge_run.py does not read"),
        (("", ["  - a+"]), r"a\+, a form"),
        (("", ["  - '[ab]'"]), r"\[ab\], a form"),
        (("", ["  - '!a'", "  - b", "  - c]"]), r"hold !a, c\], a form"),
        (("", ["  - a # why"]), "a # why, a form"),
    ],
)
def test_a_list_the_judge_cannot_read_raises(entry: tuple[str, list[str]], message: str) -> None:
    with pytest.raises(RuntimeError, match=message):
        workflow_triggers.patterns(entry, "paths")


@pytest.mark.parametrize(("text", "expected"), [
    (NAMED, ("a name", (["main"], ["src/**", "**/*.md"]))),
    (NAMED.replace("name: 'a name'\n", ""), ("a/path.yml", (["main"], ["src/**", "**/*.md"]))),
    ("name: a\non:\n  workflow_dispatch:\n", ("a", None)),
    ("name: a\non:\n  push:\n    paths:\n      - a\n", ("a", (["**"], ["a"]))),
    ("name: a\non:\n  push:\n    branches:\n      - b\n", ("a", (["b"], ["**"]))),
    ("name: a\non:\n  push:\n", ("a", (["**"], ["**"]))),
])
def test_what_starts_a_workflow_on_a_push_is_read(
    text: str, expected: tuple[str, None] | tuple[str, tuple[list[str], list[str]]]
) -> None:
    assert workflow_triggers.push_filter(text, "a/path.yml") == expected


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("name: a\n", "it has no on: block of events"),
        ("on: push\n", "it has no on: block of events"),
        (
            "on:\n  push: {branches: [main]}\n",
            r"its push trigger is written inline \(\{branches: \[main\]\}\)",
        ),
        (
            "on:\n  push:\n    paths-ignore:\n      - a\n    tags:\n      - b\n",
            "its push trigger has paths-ignore, tags, which",
        ),
        ("on:\n  push:\n    branches: [main]\n", "its push branches are written inline"),
        ("on:\n  push:\n    paths: [a]\n", "its push paths are written inline"),
    ],
)
def test_a_trigger_the_judge_cannot_read_raises(text: str, message: str) -> None:
    with pytest.raises(RuntimeError, match=message):
        workflow_triggers.push_filter(text, "a/path.yml")


@pytest.mark.parametrize(
    ("pattern", "path", "matches"),
    [
        ("src/**", "src/a.cpp", True),
        ("src/**", "src/a/b.cpp", True),
        ("src/**", "test/src/a.cpp", False),
        ("src/**", "src", False),
        ("**/*.md", "README.md", True),
        ("**/*.md", "docs/a/b.md", True),
        ("**/*.md", "a.mdx", False),
        ("*.md", "README.md", True),
        ("*.md", "docs/a.md", False),
        ("a.md", "a.md", True),
        ("a.md", "aXmd", False),
        ("a.md", "a.md\n", False),
        ("**", "a/b", True),
        (".github/*/a.yml", ".github/workflows/a.yml", True),
        (".github/*/a.yml", ".github/a/b/a.yml", False),
    ],
)
def test_a_pattern_matches_the_paths_github_would(pattern: str, path: str, matches: bool) -> None:
    assert bool(workflow_triggers.glob_regex(pattern).match(path)) is matches


@pytest.mark.parametrize(
    ("push", "expected"),
    [
        (None, []),
        ((["main"], ["src/**", "*.md"]), ["src/a.cpp", "c.md"]),
        ((["release", "ma*"], ["**"]), ["src/a.cpp", "b.txt", "c.md"]),
        ((["release"], ["**"]), []),
        ((["main"], ["lib/**"]), []),
    ],
)
def test_the_files_that_start_a_workflow_are_those_its_patterns_match(
    push: tuple[list[str], list[str]] | None, expected: list[str]
) -> None:
    assert workflow_triggers.watched(push, "main", ["src/a.cpp", "b.txt", "c.md"]) == expected
