from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

MAIN = "src/main.cpp"
pytestmark = pytest.mark.usefixtures("clauses")


@pytest.fixture(name="drop")
def fixture_drop(repository: Path, git: Callable[..., str]) -> Callable[[str], None]:
    def start(name: str) -> None:
        git(repository, "switch", "--quiet", "--create", "other")
        (repository / name).write_text("int main() { return 1; }\n")
        git(repository, "commit", "--quiet", "--all", "--message", "Change it")
        git(repository, "switch", "--quiet", "main")
        git(repository, "merge", "--quiet", "--no-ff", "--no-commit", "--strategy=ours", "other")

    return start


@pytest.mark.parametrize(
    ("name", "expected"), [(MAIN, "no clause is declared for the change"), ("README.md", "")]
)
def test_a_merge_needs_a_clause_when_it_drops_a_change_of_deltahdl(
    drop: Callable[[str], None], reasons: Callable[..., str], name: str, expected: str
) -> None:
    drop(name)
    said = reasons("git commit -m 'Merge it'")
    assert (expected in said, bool(said)) == (True, bool(expected))


def test_a_merge_that_cites_the_clause_of_what_it_drops_is_allowed(
    declare: Callable[..., dict[str, Any]],
    drop: Callable[[str], None],
    reasons: Callable[..., str],
) -> None:
    declare("6.18")
    drop(MAIN)
    assert reasons("git commit -m 'Under §6.18 a name needs a declaration.'") == ""


def test_a_merge_declared_mechanical_is_held_to_what_it_drops(
    drop: Callable[[str], None],
    reasons: Callable[..., str],
    declare: Callable[..., dict[str, Any]],
) -> None:
    drop(MAIN)
    declare(reason="format it")
    said = reasons("git commit -m 'Merge it' -m 'No clause: format it'")
    assert f"{MAIN}:1: changes 1 into 0" in said
