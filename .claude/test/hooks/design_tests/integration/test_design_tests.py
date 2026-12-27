import json
from collections.abc import Callable
from pathlib import Path

import pytest

import design_tests

DISABLED = "// Shown by Main.DISABLED_Stops, left to #70\n"


@pytest.fixture(name="left")
def fixture_left(
    repository: Path, scratch: Path, git: Callable[..., str]
) -> Callable[..., list[str]]:
    with (repository / "test/src/unit/test_main.cpp").open("a") as tests:
        tests.write("TEST_F(Main,\n       DISABLED_Stops) {}\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Test more")

    def ask(text: str, name: str = "k/one.sv") -> list[str]:
        (scratch / name).parent.mkdir(exist_ok=True)
        (scratch / name).write_text(text)
        return design_tests.missing(repository, ["HEAD"], scratch)

    return ask


@pytest.fixture(name="issue")
def fixture_issue(program: Callable[[str, str], Path]) -> Callable[..., None]:
    def leave(body: str, state: str = "OPEN") -> None:
        held = {"data": {"repository": {"i70": {"state": state, "body": body}}}}
        program("gh", f"print({json.dumps(json.dumps(held))})")

    return leave


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("module top; endmodule\n", True),
        ("// Shown by Main.Returns\n", False),
        ("// Shown by Other.Returns\n", True),
        ("// Shown by Main.Returns\n// Shown by Main.Stops\n", True),
        ("// Shown by Main.DISABLED_Stops\n", True),
    ],
)
def test_a_design_is_held_until_every_test_it_names_is_in_the_tree(
    left: Callable[..., list[str]], text: str, expected: bool
) -> None:
    assert any("pushed tree: k/one.sv." in line for line in left(text)) is expected


@pytest.mark.parametrize(
    ("body", "state", "expected"),
    [
        ("- [ ] it stops: `Main.DISABLED_Stops`\n", "OPEN", False),
        ("- [ ] it stops: `Main.DISABLED_Stops`\n", "CLOSED", True),
        ("- [ ] it stops: `Main.DISABLED_StopsLater`\n", "OPEN", True),
    ],
)
def test_a_disabled_test_is_listed_by_the_open_issue_named_with_it(
    left: Callable[..., list[str]], issue: Callable[..., None], body: str, state: str,
    expected: bool,
) -> None:
    issue(body, state)
    assert bool(left(DISABLED)) is expected


def test_an_issue_that_does_not_exist_lists_no_test(
    left: Callable[..., list[str]], program: Callable[[str, str], Path]
) -> None:
    told = {"data": {"repository": {"i70": None}}, "errors": [{"type": "NOT_FOUND"}]}
    program("gh", f"print({json.dumps(json.dumps(told))})")
    assert left(DISABLED) != []


@pytest.mark.parametrize(
    ("name", "expected"),
    [("one.v", True), ("one.svh", True), ("a/one.vh", True), ("one.txt", False)],
)
def test_every_file_of_systemverilog_is_a_design(
    left: Callable[..., list[str]], name: str, expected: bool
) -> None:
    assert bool(left("module top; endmodule\n", name)) is expected


def test_a_design_that_is_not_utf_8_is_read(
    left: Callable[..., list[str]], scratch: Path
) -> None:
    (scratch / "odd.sv").write_bytes(b"// Shown by Main.Returns\n// \xff\n")
    assert left("// Shown by Main.Returns\n") == []


def test_an_event_without_a_scratchpad_is_told_of(repository: Path) -> None:
    assert design_tests.missing(repository, ["HEAD"], None) == [design_tests.NO_SCRATCH]
