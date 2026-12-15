import subprocess
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace

import pytest

CONTENTS = ["    1. Boxes ..... 9", "    1.1 Lids ..... 9", "    2. Keys ..... 10", ""]
BODY = [
    "A Made-up Standard",
    "",
    "    1. Boxes",
    "",
    "",
    "    A box holds things.",
    "",
    "      It has a lid.",
    "",
    "    IEEE Std 1800-2023",
    "    Copyright © 2026 Nobody",
    "    12",
    "",
    "    1.1 Lids",
    "    A lid closes a box.",
    "    7. seven is the seventh item",
    "    1.1.1 Hinges",
    "    A hinge holds a LID.",
    "Copyright © 2026 lid makers",
    "    2. Keys",
    *[f"    Key {number}" for number in range(1, 401)],
    "    Annex A",
    "    Grammar",
    "    A.1 Words",
    "    A word.",
]
PDFTOTEXT = """
source, target = sys.argv[-2:]
with open(target, "w") as text:
    text.write(open(source).read())
"""
pytestmark = pytest.mark.usefixtures("home")


@pytest.fixture(name="home")
def fixture_home(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, program: Callable[[str, str], Path]
) -> Path:
    folder = tmp_path / "home"
    folder.mkdir()
    monkeypatch.setenv("HOME", str(folder))
    (folder / "IEEE 1800-2023.pdf").write_text("\n".join(CONTENTS + BODY))
    (folder / "IEEE 1800.2-2020.pdf").write_text("    1. Verification\n    A test.\n")
    program("pdftotext", PDFTOTEXT)
    return folder


@pytest.fixture(name="lrm")
def fixture_lrm(run_script: Callable[..., SimpleNamespace]) -> Callable[..., SimpleNamespace]:
    def run(*arguments: str) -> SimpleNamespace:
        return run_script("lrm.py", *arguments)

    return run


def test_the_program_explains_itself(lrm: Callable[..., SimpleNamespace]) -> None:
    result = lrm("--help")
    assert (
        result.code,
        "python3 .claude/scripts/lrm.py search 'default correspondence'" in result.out,
    ) == (0, True)


def test_a_clause_is_shown_with_its_own_text_alone(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("show", "1").out == [
        "=== IEEE 1800-2023 §1 Boxes (part 1 of 1)",
        "1. Boxes",
        "",
        "A box holds things.",
        "",
        "  It has a lid.",
        "--- subclauses: 1.1",
        "[lrm-read 1800-2023 1 part 1/1 lines 5]",
    ]


def test_a_numbered_item_in_the_text_starts_no_clause(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("show", "1.1").out == [
        "=== IEEE 1800-2023 §1.1 Lids (part 1 of 1)",
        "1.1 Lids",
        "A lid closes a box.",
        "7. seven is the seventh item",
        "--- subclauses: 1.1.1",
        "[lrm-read 1800-2023 1.1 part 1/1 lines 3]",
    ]


def test_an_annex_is_shown(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("show", "Annex A").out == [
        "=== IEEE 1800-2023 §A Annex A (part 1 of 1)",
        "Annex A",
        "Grammar",
        "--- subclauses: A.1",
        "[lrm-read 1800-2023 A part 1/1 lines 2]",
    ]


def test_the_last_clause_runs_to_the_end(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("show", "A.1").out[1:] == [
        "A.1 Words",
        "A word.",
        "[lrm-read 1800-2023 A.1 part 1/1 lines 2]",
    ]


def test_several_clauses_are_shown_in_turn(lrm: Callable[..., SimpleNamespace]) -> None:
    assert [line for line in lrm("show", "1.1.1", "A.1").out if line.startswith("===")] == [
        "=== IEEE 1800-2023 §1.1.1 Hinges (part 1 of 1)",
        "=== IEEE 1800-2023 §A.1 Words (part 1 of 1)",
    ]


@pytest.mark.parametrize(
    ("part", "first", "ending"),
    [
        (
            "1",
            "2. Keys",
            [
                "--- continue with: python3 .claude/scripts/lrm.py --doc 1800-2023 show 2 --part 2",
                "[lrm-read 1800-2023 2 part 1/3 lines 180]",
            ],
        ),
        (
            "2",
            "Key 180",
            [
                "--- continue with: python3 .claude/scripts/lrm.py --doc 1800-2023 show 2 --part 3",
                "[lrm-read 1800-2023 2 part 2/3 lines 180]",
            ],
        ),
        ("3", "Key 360", ["Key 400", "[lrm-read 1800-2023 2 part 3/3 lines 41]"]),
    ],
)
def test_a_long_clause_is_shown_in_parts(
    lrm: Callable[..., SimpleNamespace], part: str, first: str, ending: list[str]
) -> None:
    shown = lrm("show", "2", "--part", part).out
    assert (shown[1], shown[-2:]) == (first, ending)


@pytest.mark.parametrize(
    ("arguments", "message"),
    [
        (["2", "--part", "4"], "§2 has 3 part(s).\n"),
        (["2", "--part", "0"], "§2 has 3 part(s).\n"),
        (["9.9"], "§9.9: no such clause in IEEE 1800-2023.\n"),
    ],
)
def test_what_is_not_there_is_not_shown(
    lrm: Callable[..., SimpleNamespace], arguments: list[str], message: str
) -> None:
    result = lrm("show", *arguments)
    assert (result.code, result.out, result.err) == (1, [], message)


def test_a_missing_clause_does_not_hide_the_others(lrm: Callable[..., SimpleNamespace]) -> None:
    result = lrm("show", "9.9", "A.1")
    assert (result.code, result.out[-1]) == (1, "[lrm-read 1800-2023 A.1 part 1/1 lines 2]")


def test_the_other_standard_is_read_from_its_own_pdf(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("--doc", "1800.2-2020", "show", "1").out == [
        "=== IEEE 1800.2-2020 §1 Verification (part 1 of 1)",
        "1. Verification",
        "A test.",
        "[lrm-read 1800.2-2020 1 part 1/1 lines 2]",
    ]


@pytest.mark.parametrize(
    ("pattern", "expected"),
    [
        (
            "lid",
            [
                "§1: It has a lid.",
                "§1.1: 1.1 Lids",
                "§1.1: A lid closes a box.",
                "§1.1.1: A hinge holds a LID.",
            ],
        ),
        ("made-up", []),
        ("^ +a box", ["§1: A box holds things."]),
        ("nobody", []),
    ],
)
def test_a_search_gives_each_line_with_its_clause(
    lrm: Callable[..., SimpleNamespace], pattern: str, expected: list[str]
) -> None:
    result = lrm("search", pattern)
    assert (result.code, result.out) == (0, expected)


@pytest.mark.parametrize(
    ("arguments", "marker"),
    [
        (["work", "1.1", "A"], "[lrm-work 1800-2023 1.1,A]"),
        (["work", "§1.1", "1.1", "1.1."], "[lrm-work 1800-2023 1.1]"),
        (["--doc", "1800.2-2020", "work", "1"], "[lrm-work 1800.2-2020 1]"),
        (["work", "--none", "a rename"], "[lrm-work-none] a rename"),
    ],
)
def test_what_a_change_rests_on_is_declared_with_a_marker(
    lrm: Callable[..., SimpleNamespace], arguments: list[str], marker: str
) -> None:
    result = lrm(*arguments)
    assert (result.code, result.out[-1]) == (0, marker)


def test_nothing_is_declared_when_one_clause_is_missing(
    lrm: Callable[..., SimpleNamespace],
) -> None:
    result = lrm("work", "1.1", "9.9")
    assert (
        (result.code, result.out, result.err)
        == (1, [], "§9.9: no such clause in IEEE 1800-2023; nothing is declared.\n")
    )


@pytest.mark.parametrize(
    "arguments",
    [
        ["work"],
        ["work", "1.1", "--none", "a rename"],
        [],
        ["--doc", "1800-2017", "show", "1"],
        ["show"],
    ],
)
def test_a_command_that_makes_no_sense_is_refused(
    lrm: Callable[..., SimpleNamespace], arguments: list[str]
) -> None:
    assert lrm(*arguments).code == 2


def test_the_text_is_taken_from_the_pdf_once(
    lrm: Callable[..., SimpleNamespace], program: Callable[[str, str], Path]
) -> None:
    lrm("show", "1")
    program("pdftotext", "sys.exit('it ran again')")
    assert lrm("search", "hinge").code == 0


def test_the_index_is_made_afresh_when_asked_for(
    lrm: Callable[..., SimpleNamespace], home: Path
) -> None:
    lrm("show", "1")
    (home / ".cache/deltahdl-lrm/1800-2023.txt").write_text("    1. Crates\n    A crate.\n")
    codes = [lrm("index").code, lrm("show", "1").out[1]]
    assert codes == [0, "1. Crates"]


@pytest.fixture(name="cut_short")
def fixture_cut_short(
    lrm: Callable[..., SimpleNamespace], program: Callable[[str, str], Path]
) -> Callable[..., SimpleNamespace]:
    program("pdftotext", PDFTOTEXT.replace("open(source).read()", "'    1. Boxes'") + "sys.exit(1)")
    with pytest.raises(subprocess.CalledProcessError):
        lrm("show", "1")
    program("pdftotext", PDFTOTEXT)
    return lrm


def test_a_text_cut_short_by_a_failure_is_never_taken_for_the_standard(
    cut_short: Callable[..., SimpleNamespace],
) -> None:
    assert cut_short("show", "A.1").code == 0
