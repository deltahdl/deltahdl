import json
from collections.abc import Callable
from pathlib import Path

import pytest

import design_readings
import design_tests

BODY = "module top; endmodule\n"
DISABLED = "// Shown by Main.DISABLED_Stops, left to #70\n"
UNREAD = "agree on: k/one.sv."
UNSHOWN = "pushed tree: k/one.sv."
ACCEPTED = "// Requires: accepted\n"
OPEN = "// Requires: open\n"


@pytest.fixture(name="read_alike")
def fixture_read_alike(scratch: Path) -> Callable[[Path], None]:
    def agree(design: Path) -> None:
        text = design_readings.text_of(design)
        said = design_readings.REQUIRES.findall(text)[0]
        key = design_readings.key_of(text)
        for by in (design_readings.SESSION, "a1"):
            design_readings.note(scratch, {"key": key, "by": by, "said": said, "outcome": said})

    return agree


@pytest.fixture(name="left")
def fixture_left(
    repository: Path, scratch: Path, git: Callable[..., str], read_alike: Callable[[Path], None]
) -> Callable[..., str]:
    with (repository / "test/src/unit/test_main.cpp").open("a") as tests:
        tests.write("TEST_F(Main,\n       DISABLED_Stops) {}\n")
    git(repository, "commit", "--quiet", "--all", "--message", "Test more")

    def ask(notes: str, name: str = "k/one.sv") -> str:
        design = scratch / name
        design.parent.mkdir(exist_ok=True)
        design.write_text(notes + BODY)
        if design_readings.REQUIRES.search(notes):
            read_alike(design)
        return "\n".join(design_tests.missing(repository, ["HEAD"], scratch))

    return ask


@pytest.fixture(name="issue")
def fixture_issue(program: Callable[[str, str], Path]) -> Callable[..., None]:
    def leave(body: str = "", state: str = "OPEN", label: str = "hooks") -> None:
        labels = {"nodes": [{"name": label}]}
        held = {"data": {"repository": {"i70": {"state": state, "body": body, "labels": labels}}}}
        program("gh", f"print({json.dumps(json.dumps(held))})")

    return leave


@pytest.mark.parametrize("notes", ["", "// Shown by Main.Returns\n"])
def test_a_design_nobody_read_is_held(left: Callable[..., str], notes: str) -> None:
    assert UNREAD in left(notes)


@pytest.mark.parametrize(
    ("notes", "expected"),
    [
        ("", True),
        ("// Shown by Main.Returns\n", False),
        ("// Shown by Other.Returns\n", True),
        ("// Shown by Main.Returns\n// Shown by Main.Stops\n", True),
        ("// Shown by Main.DISABLED_Stops\n", True),
    ],
)
def test_a_design_read_alike_is_held_until_every_test_it_names_is_in_the_tree(
    left: Callable[..., str], notes: str, expected: bool
) -> None:
    assert (UNSHOWN in left(ACCEPTED + notes)) is expected


@pytest.mark.parametrize(
    ("body", "state", "expected"),
    [
        ("- [ ] it stops: `Main.DISABLED_Stops`\n", "OPEN", False),
        ("- [ ] it stops: `Main.DISABLED_Stops`\n", "CLOSED", True),
        ("- [ ] it stops: `Main.DISABLED_StopsLater`\n", "OPEN", True),
    ],
)
def test_a_disabled_test_is_listed_by_the_open_issue_named_with_it(
    left: Callable[..., str], issue: Callable[..., None], body: str, state: str, expected: bool
) -> None:
    issue(body, state)
    assert (UNSHOWN in left(ACCEPTED + DISABLED)) is expected


@pytest.mark.parametrize(
    ("notes", "label", "expected"),
    [
        ("// Left open to #70\n", "needs decision", False),
        ("// Left open to #70\n", "hooks", True),
        ("// Shown by Main.Returns\n", "needs decision", True),
    ],
)
def test_a_design_the_standard_leaves_open_waits_for_a_decision_without_a_test(
    left: Callable[..., str], issue: Callable[..., None], notes: str, label: str, expected: bool
) -> None:
    issue(label=label)
    assert (UNSHOWN in left(OPEN + notes)) is expected


def test_an_issue_that_does_not_exist_lists_no_test(
    left: Callable[..., str], program: Callable[[str, str], Path]
) -> None:
    told = {"data": {"repository": {"i70": None}}, "errors": [{"type": "NOT_FOUND"}]}
    program("gh", f"print({json.dumps(json.dumps(told))})")
    assert UNSHOWN in left(ACCEPTED + DISABLED)


@pytest.mark.parametrize(
    ("name", "expected"),
    [
        ("one.v", True),
        ("one.svh", True),
        ("a/one.vh", True),
        ("one.txt", False),
        ("readings/one.sv", False),
    ],
)
def test_every_file_of_systemverilog_but_a_readers_copy_is_a_design(
    left: Callable[..., str], name: str, expected: bool
) -> None:
    assert (f"agree on: {name}." in left("", name)) is expected


def test_an_event_without_a_scratchpad_is_told_of(repository: Path) -> None:
    assert design_tests.missing(repository, ["HEAD"], None) == [design_tests.NO_SCRATCH]
