from collections.abc import Callable
from pathlib import Path

import pytest

import test_readings

UNIT = "test/src/unit/test_more.cpp"
MAIN = "src/main.cpp"
SEVEN = "module t; initial $display(7); endmodule"
EIGHT = "module u; initial $display(8); endmodule"
PRINTS = f'TEST(Main, Prints) {{\n  EXPECT_EQ(Run("{SEVEN}"), "7\\n");\n}}\n'
BOTH = f'TEST(Main, Prints) {{\n  Expect("{SEVEN}", "7\\n");\n  Expect("{EIGHT}", "8\\n");\n}}\n'
PIECES = 'TEST(Main, Prints) {\n  EXPECT_EQ(Run("module t; " + body), "7\\n");\n}\n'
CALLS_C = PRINTS.replace("Run(", "vpi_printf(")
OFF = PRINTS.replace("Prints", "DISABLED_Prints")
FEWER = "hold more designs than two readings of the standard agree on: "
OTHERWISE = "do not hold the text that both readings say their design prints: Main.Prints."
NO_TEST = "adds or changes no test: "
EXCUSE = "Change it\n\nNo design: {}: it is made up"


@pytest.fixture(name="commit")
def fixture_commit(repository: Path, git: Callable[..., str]) -> Callable[..., None]:
    def run(text: str, message: str = "Change it", name: str = UNIT) -> None:
        place = repository / name
        place.parent.mkdir(parents=True, exist_ok=True)
        place.write_text(text)
        git(repository, "add", "--all")
        git(repository, "commit", "--quiet", "--message", message)

    return run


@pytest.fixture(name="rewrite")
def fixture_rewrite(
    commit: Callable[..., None], repository: Path, git: Callable[..., str]
) -> Callable[..., None]:
    def run(after: str, message: str = "Change it", name: str = UNIT) -> None:
        commit(PRINTS)
        git(repository, "push", "--quiet", "origin", "main")
        (repository / UNIT).unlink()
        commit(after, message, name)

    return run


@pytest.fixture(name="read")
def fixture_read(scratch: Path, read_alike: Callable[[Path], None]) -> Callable[..., None]:
    def run(design: str, outcome: str, test: str = "Main.Prints") -> None:
        path = scratch / f"{len([*scratch.glob('*.sv')])}.sv"
        path.write_text(f"// Requires: {outcome}\n// Shown by {test}\n{design}\n")
        read_alike(path)

    return run


@pytest.fixture(name="told")
def fixture_told(repository: Path, scratch: Path) -> Callable[[], str]:
    return lambda: "\n".join(test_readings.missing(repository, ["HEAD"], scratch))


@pytest.mark.parametrize(
    ("reading", "held"),
    [
        (('prints "7"', "Main.Prints"), False),
        (('prints "7"', "Main.Returns"), True),
        (("open", "Main.Prints"), True),
    ],
)
def test_a_new_test_waits_until_two_readings_of_its_design_agree(
    commit: Callable[..., None], read: Callable[..., None], told: Callable[[], str],
    reading: tuple[str, str], held: bool,
) -> None:
    commit(PRINTS)
    read(SEVEN, *reading)
    assert (f"{FEWER}Main.Prints (0 of 1)." in told()) is held


def test_a_design_that_was_never_read_leaves_its_test_waiting(
    commit: Callable[..., None], told: Callable[[], str]
) -> None:
    commit(PRINTS)
    assert f"{FEWER}Main.Prints (0 of 1)." in told()


@pytest.mark.parametrize(("designs", "held"), [([SEVEN], True), ([SEVEN, EIGHT], False)])
def test_every_design_of_a_test_is_read(
    commit: Callable[..., None], read: Callable[..., None], told: Callable[[], str],
    designs: list[str], held: bool,
) -> None:
    commit(BOTH)
    for design in designs:
        read(design, 'prints "7"' if design == SEVEN else 'prints "8"')
    assert (f"{FEWER}Main.Prints (1 of 2)." in told()) is held


@pytest.mark.parametrize(
    ("outcome", "held"), [('prints "7"', False), ('prints "8"', True), ("accepted", False)]
)
def test_a_test_holds_the_text_both_readings_gave(
    commit: Callable[..., None], read: Callable[..., None], told: Callable[[], str],
    outcome: str, held: bool,
) -> None:
    commit(PRINTS)
    read(SEVEN, outcome)
    assert (OTHERWISE in told()) is held


@pytest.mark.parametrize(
    ("text", "excused", "held"),
    [
        (PIECES, "Main.Prints", False),
        (PIECES, "Main.*", False),
        (PIECES, "Main.Returns", True),
        (CALLS_C, "Main.Prints", False),
        (PRINTS, "Main.Prints", True),
    ],
)
def test_a_new_design_is_not_excused(
    commit: Callable[..., None], told: Callable[[], str], text: str, excused: str, held: bool
) -> None:
    commit(text, EXCUSE.format(excused))
    assert (FEWER in told()) is held


@pytest.mark.parametrize(
    ("after", "name", "held"),
    [
        (PRINTS.replace("Main", "Other"), UNIT, False),
        (PRINTS, "test/src/unit/test_other.cpp", False),
        (PRINTS.replace("7\\n", "8\\n"), UNIT, True),
        (OFF, UNIT, True),
    ],
)
def test_a_test_is_asked_about_only_when_it_says_something_else(
    rewrite: Callable[..., None], told: Callable[[], str], after: str, name: str, held: bool
) -> None:
    rewrite(after, name=name)
    assert (FEWER in told()) is held


def test_an_old_design_whose_test_was_rewritten_may_be_excused(
    rewrite: Callable[..., None], told: Callable[[], str]
) -> None:
    rewrite(PRINTS.replace("Run(", "RunAll("), EXCUSE.format("Main.Prints"))
    assert told() == ""


def test_a_test_taken_out_again_by_the_same_push_is_not_asked_about(
    commit: Callable[..., None], told: Callable[[], str]
) -> None:
    commit(PRINTS)
    commit("int kept;\n")
    assert told() == ""


@pytest.mark.parametrize(
    ("name", "message", "held"),
    [
        (MAIN, "Change it", True),
        (MAIN, EXCUSE.format("src"), False),
        (MAIN, "Change it\n\nNo clause: format it", False),
        ("lib/cpp/a.h", "Change it", False),
        ("src/notes.txt", "Change it", False),
    ],
)
def test_a_change_of_what_deltahdl_does_comes_with_a_test(
    commit: Callable[..., None], told: Callable[[], str], name: str, message: str, held: bool
) -> None:
    commit("int more;\n", message, name)
    assert (f"{NO_TEST}{name}." in told()) is held


def test_a_change_with_a_test_that_was_read_goes_out(
    commit: Callable[..., None], read: Callable[..., None], told: Callable[[], str]
) -> None:
    commit("int more;\n", name=MAIN)
    commit(PRINTS)
    read(SEVEN, 'prints "7"')
    assert told() == ""


def test_without_a_scratchpad_the_readings_are_unknown(repository: Path) -> None:
    assert "names no scratchpad" in test_readings.missing(repository, ["HEAD"], None)[0]
