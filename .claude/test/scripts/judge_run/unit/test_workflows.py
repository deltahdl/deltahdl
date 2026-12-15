from collections.abc import Callable
from typing import Any

import pytest

import judge_run

SHA = "a" * 40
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
    assert judge_run.mapping(lines) == expected


def test_a_line_that_is_no_key_raises() -> None:
    with pytest.raises(RuntimeError, match="^the line '- a' is not a key"):
        judge_run.mapping(["- a"])


def test_the_patterns_of_a_list_are_read_without_their_quotes() -> None:
    assert judge_run.patterns(("", ["  - src/**", "  - 'a.md'", '  - "b"']), "paths") == [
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
        judge_run.patterns(entry, "paths")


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
    assert judge_run.push_filter(text, "a/path.yml") == expected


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
        judge_run.push_filter(text, "a/path.yml")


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
    assert bool(judge_run.glob_regex(pattern).match(path)) is matches


@pytest.fixture(name="tree")
def fixture_tree(monkeypatch: pytest.MonkeyPatch) -> Callable[..., dict[str, list[str]]]:
    def serve(files: list[str], **workflows: str) -> dict[str, list[str]]:
        texts = {
            f"{SHA}:.github/workflows/{name.replace('_', '.')}": text
            for name, text in workflows.items()
        }
        listing = "\n".join(name.replace("_", ".") for name in workflows)
        monkeypatch.setattr(judge_run, "pushed_files", lambda sha: files)
        monkeypatch.setattr(
            judge_run,
            "run",
            lambda arguments: texts[arguments[-1]] if arguments[1] == "show" else listing,
        )
        return judge_run.watching(SHA)

    return serve


@pytest.mark.parametrize(("files", "expected"), [
    (["src/a.cpp", "b.txt", "c.md"], {"a name": ["src/a.cpp", "c.md"]}), (["b.txt"], {}), ([], {}),
])
def test_a_workflow_is_expected_when_the_push_changed_a_file_it_watches(
    tree: Callable[..., dict[str, list[str]]], files: list[str], expected: dict[str, Any]
) -> None:
    assert tree(files, a_yml=NAMED) == expected


@pytest.mark.parametrize(
    "workflows",
    [
        {"a_txt": "not a workflow"},
        {"a_yml": "on:\n  workflow_dispatch:\n"},
        {"a_yaml": NAMED.replace("- main", "- release")},
    ],
)
def test_a_file_that_starts_nothing_on_main_is_not_expected(
    tree: Callable[..., dict[str, list[str]]], workflows: dict[str, Any]
) -> None:
    assert tree(["src/a.cpp"], **workflows) == {}


def test_every_workflow_that_watches_the_push_is_expected(
    tree: Callable[..., dict[str, list[str]]],
) -> None:
    assert tree(
        ["c.md"], a_yml=NAMED, b_yaml=NAMED.replace("a name", "another"), c_bak="parked"
    ) == {"a name": ["c.md"], "another": ["c.md"]}


def test_a_workflow_the_judge_cannot_read_is_named(
    tree: Callable[..., dict[str, list[str]]],
) -> None:
    with pytest.raises(
        RuntimeError, match="^.github/workflows/a.yml at aaaaaaaaa: it has no on: block"
    ):
        tree(["src/a.cpp"], a_yml="on: push\n")
