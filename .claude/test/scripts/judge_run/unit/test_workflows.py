from collections.abc import Callable
from typing import Any

import pytest

import judge_run

SHA = "a" * 40
NAMED = (
    "name: 'a name'\non:\n  push:\n    branches:\n      - main\n    paths:\n      - src/**\n      -"
    ' "**/*.md"\n  workflow_dispatch:\n'
)


@pytest.fixture(name="tree")
def fixture_tree(monkeypatch: pytest.MonkeyPatch) -> Callable[..., dict[str, list[str]]]:
    def serve(files: list[str], **workflows: str) -> dict[str, list[str]]:
        texts = {
            f"{SHA}:.github/workflows/{name.replace('_', '.')}": text
            for name, text in workflows.items()
        }
        listing = "".join(f"{name.replace('_', '.')}\0" for name in workflows)
        monkeypatch.setattr(judge_run, "pushed_files", lambda sha: files)
        monkeypatch.setattr(
            judge_run,
            "run",
            lambda arguments: texts[arguments[-1]] if arguments[1] == "show" else listing,
        )
        return judge_run.watching(SHA, judge_run.workflows(SHA))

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
        ["c.md"],
        a_yml=NAMED,
        b_yaml=NAMED.replace("a name", "another"),
        c_bak="parked",
        **{"d e_yml": NAMED.replace("a name", "a third")},
    ) == {"a name": ["c.md"], "another": ["c.md"], "a third": ["c.md"]}


def test_a_workflow_the_judge_cannot_read_is_named(
    tree: Callable[..., dict[str, list[str]]],
) -> None:
    with pytest.raises(
        RuntimeError, match="^.github/workflows/a.yml at aaaaaaaaa: it has no on: block"
    ):
        tree(["src/a.cpp"], a_yml="on: push\n")
