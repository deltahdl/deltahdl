import html
import json
import os
import subprocess
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace

import pytest

FONTS = [
    '<fontspec id="0" size="14" family="AB+CourierNew" color="#000000"/>',
    '<fontspec id="1" size="15" family="AB+TimesNewRoman" color="#000000"/>',
    '<fontspec id="2" size="14" family="AB+CourierNew,Bold" color="#ff0000"/>',
]
STYLES = {
    "code": (0, 0, 15),
    "prose": (1, 0, 15),
    "red": (2, 0, 15),
    "sup": (1, -4, 10),
    "sub": (1, 9, 10),
}
Line = str | list[tuple[str, str]]
CONTENTS: list[Line] = ["    1. Boxes ..... 9", "    1.1 Lids ..... 9", "    2. Keys ..... 10"]
BOXES: list[Line] = [
    "A Made-up Standard",
    "",
    "    1. Boxes",
    "",
    "",
    "    A box holds things.",
    "",
    "      It has a lid.",
]
LIDS: list[Line] = [
    "    1.1 Lids",
    "    A lid closes a box.",
    "    7. seven is the seventh item",
    "    1.1.1 Hinges",
    "    A hinge holds a LID.",
    [("    IEEE Std 1800-2005 was not self-contained.", "prose")],
    "    12",
    [
        ("    queue ::= ", "prose"),
        ("[ $", "red"),
        (" [ ", "prose"),
        (":", "red"),
        (" n ] ", "prose"),
        ("]", "red"),
    ],
    [("    The ", "prose"), ("first()", "code"), (" method", "prose"), ("6", "sup")],
    [("    w", "prose"), ("i", "sub"), (" weighs", "prose")],
    "    string s;",
]
KEYS: list[Line] = ["    2. Keys", *[f"    Key {number}" for number in range(1, 401)]]
GRAMMAR: list[Line] = ["    Annex A", "    Grammar", "    A.1 Words", "    A word."]
STANDARD = [
    CONTENTS,
    BOXES,
    LIDS,
    *[KEYS[start : start + 40] for start in range(0, 401, 40)],
    GRAMMAR,
]
PDFTOHTML = """
source, target = sys.argv[-2:]
if sys.argv[1:-2] != ["-xml", "-i", "-enc", "UTF-8"]:
    sys.exit(f"unexpected arguments {sys.argv}")
print("Page-1\\n link to page 3")
with open(target + ".xml", "w") as xml:
    xml.write(open(source).read())
"""
MARKS = "`x` is boldface red or constant-width there, ^x raised, _x lowered"
pytestmark = pytest.mark.usefixtures("home")


def runs_of(row: int, line: Line) -> list[str]:
    segments = [(line, "code")] if isinstance(line, str) else line
    indent = len(segments[0][0]) - len(segments[0][0].lstrip())
    left, texts = 100 + 8 * indent, []
    for number, (words, style) in enumerate(segments):
        words = words.lstrip() if number == 0 else words
        font, shift, height = STYLES[style]
        if words:
            texts.append(
                f'<text top="{200 + 20 * row + shift}" left="{left}" width="{8 * len(words)}"'
                f' height="{height}" font="{font}">{html.escape(words, quote=False)}</text>'
            )
        left += 8 * len(words)
    return texts


def pdf(pages: list[list[Line]], title: str = "IEEE Std 1800-2023") -> str:
    out = ['<?xml version="1.0" encoding="UTF-8"?>', '<pdf2xml producer="poppler">']
    for number, lines in enumerate(pages, 1):
        out.append(
            f'<page number="{number}" position="absolute" top="0" left="0" height="1188"'
            ' width="918">'
        )
        out += [f"\t{font}" for font in FONTS] if number == 1 else []
        out += runs_of(-8, [(title, "prose")]) + runs_of(47, [(str(number), "prose")])
        for row, line in enumerate(lines):
            out += runs_of(row, line)
        out.append("</page>")
    return "\n".join([*out, "</pdf2xml>", ""])


@pytest.fixture(name="home")
def fixture_home(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, program: Callable[[str, str], Path]
) -> Path:
    folder = tmp_path / "home"
    folder.mkdir()
    monkeypatch.setenv("HOME", str(folder))
    (folder / "IEEE 1800-2023.pdf").write_text(pdf(STANDARD))
    (folder / "IEEE 1800.2-2020.pdf").write_text(
        pdf([["    1. Verification", "    A test."], ["    2. Reports"]], "IEEE Std 1800.2-2020")
    )
    program("pdftohtml", PDFTOHTML)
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


def source(home: Path, pages: str, doc: str = "1800-2023") -> str:
    return f"--- read from PDF {pages} of {home}/IEEE {doc}.pdf: {MARKS}"


def test_a_clause_is_shown_with_its_own_text_alone(
    lrm: Callable[..., SimpleNamespace], home: Path
) -> None:
    assert lrm("show", "1").out == [
        "=== IEEE 1800-2023 §1 Boxes (part 1 of 1)",
        "1. Boxes",
        "",
        "A box holds things.",
        "",
        "  It has a lid.",
        source(home, "page 2"),
        "--- subclauses: 1.1",
        "[lrm-read 1800-2023 1 part 1/1 lines 5]",
    ]


def test_a_numbered_item_in_the_text_starts_no_clause(
    lrm: Callable[..., SimpleNamespace], home: Path
) -> None:
    assert lrm("show", "1.1").out == [
        "=== IEEE 1800-2023 §1.1 Lids (part 1 of 1)",
        "1.1 Lids",
        "A lid closes a box.",
        "7. seven is the seventh item",
        source(home, "page 3"),
        "--- subclauses: 1.1.1",
        "[lrm-read 1800-2023 1.1 part 1/1 lines 3]",
    ]


def test_what_the_type_says_is_kept(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("show", "1.1.1").out[1:-2] == [
        "1.1.1 Hinges",
        "A hinge holds a LID.",
        "IEEE Std 1800-2005 was not self-contained.",
        "12",
        "queue ::= `[ $` [ `:` n ] `]`",
        "The `first()` method^6",
        "w_i weighs",
        "string s;",
    ]


def test_an_annex_is_shown(lrm: Callable[..., SimpleNamespace], home: Path) -> None:
    assert lrm("show", "Annex A").out == [
        "=== IEEE 1800-2023 §A Annex A (part 1 of 1)",
        "Annex A",
        "Grammar",
        source(home, "page 15"),
        "--- subclauses: A.1",
        "[lrm-read 1800-2023 A part 1/1 lines 2]",
    ]


def test_the_last_clause_runs_to_the_end(lrm: Callable[..., SimpleNamespace], home: Path) -> None:
    assert lrm("show", "A.1").out[1:] == [
        "A.1 Words",
        "A word.",
        source(home, "page 15"),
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
                "pages 4-8",
                "--- continue with: python3 .claude/scripts/lrm.py --doc 1800-2023 show 2 --part 2",
                "[lrm-read 1800-2023 2 part 1/3 lines 180]",
            ],
        ),
        (
            "2",
            "Key 180",
            [
                "pages 8-12",
                "--- continue with: python3 .claude/scripts/lrm.py --doc 1800-2023 show 2 --part 3",
                "[lrm-read 1800-2023 2 part 2/3 lines 180]",
            ],
        ),
        ("3", "Key 360", ["pages 13-14", "[lrm-read 1800-2023 2 part 3/3 lines 41]"]),
    ],
)
def test_a_long_clause_is_shown_in_parts(
    lrm: Callable[..., SimpleNamespace], home: Path, part: str, first: str, ending: list[str]
) -> None:
    shown = lrm("show", "2", "--part", part).out
    pages, *rest = ending
    assert (shown[1], shown[-len(ending) :]) == (first, [source(home, pages), *rest])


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


def test_the_other_standard_is_read_from_its_own_pdf(
    lrm: Callable[..., SimpleNamespace], home: Path
) -> None:
    assert lrm("--doc", "1800.2-2020", "show", "1").out == [
        "=== IEEE 1800.2-2020 §1 Verification (part 1 of 1)",
        "1. Verification",
        "A test.",
        source(home, "page 1", "1800.2-2020"),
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
        ("IEEE Std", ["§1.1.1: IEEE Std 1800-2005 was not self-contained."]),
        ("^ +1$", []),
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
        (["work", "--for", "70", "1.1"], "[lrm-work 1800-2023 1.1]"),
    ],
)
def test_what_a_change_rests_on_is_declared_with_a_marker(
    lrm: Callable[..., SimpleNamespace], arguments: list[str], marker: str
) -> None:
    result = lrm(*arguments)
    assert (result.code, result.out[-1]) == (0, marker)


def test_a_declaration_says_what_the_change_is_for(lrm: Callable[..., SimpleNamespace]) -> None:
    result = lrm("work", "--for", "70", "--for", "Suite.Case", "1.1")
    assert result.out[:2] == ["The next change is for 70.", "The next change is for Suite.Case."]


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
    program("pdftohtml", "sys.exit('it ran again')")
    assert lrm("search", "hinge").code == 0


def test_a_pdf_is_read_in_the_container_where_its_reader_is_not_installed(
    lrm: Callable[..., SimpleNamespace],
    home: Path,
    program: Callable[[str, str], Path],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    before = 'at = sys.argv.index("pdftohtml")\nsys.argv[:] = sys.argv[at:]\n'
    options = home / "options"
    docker = program(
        "docker", f"open({str(options)!r}, 'w').write(json.dumps(sys.argv))\n{before}{PDFTOHTML}"
    )
    (home / "bare").mkdir()
    (home / "bare/docker").symlink_to(docker)
    monkeypatch.setenv("PATH", str(home / "bare"))
    shown = lrm("show", "1").out[1]
    pdf_path = home / "IEEE 1800-2023.pdf"
    words = json.loads(options.read_text())
    assert (shown, words[1:5], words[7:9]) == (
        "1. Boxes",
        ["run", "--rm", "--volume", f"{pdf_path}:{pdf_path}:ro"],
        ["deltahdl-tools", "pdftohtml"],
    )


def test_a_pdf_newer_than_its_text_is_read_again(
    lrm: Callable[..., SimpleNamespace], home: Path
) -> None:
    lrm("show", "1")
    standard = home / "IEEE 1800-2023.pdf"
    standard.write_text(pdf([["    1. Crates", "    A crate."], ["    2. Keys"]]))
    later = standard.stat().st_mtime + 100
    os.utime(standard, (later, later))
    assert lrm("show", "1").out[1:3] == ["1. Crates", "A crate."]


def test_a_text_newer_than_its_index_is_indexed_again(
    lrm: Callable[..., SimpleNamespace], home: Path
) -> None:
    lrm("show", "1")
    text = home / ".cache/deltahdl-lrm/1800-2023.layout2.txt"
    text.write_text("    1. Crates\n    A crate.\n")
    later = text.stat().st_mtime + 100
    os.utime(text, (later, later))
    assert lrm("show", "1").out[1] == "1. Crates"


def test_the_index_is_made_afresh_when_asked_for(
    lrm: Callable[..., SimpleNamespace], home: Path
) -> None:
    lrm("show", "1")
    (home / ".cache/deltahdl-lrm/1800-2023.layout2.txt").write_text("    1. Crates\n    A crate.\n")
    codes = [lrm("index").code, lrm("show", "1").out[1]]
    assert codes == [0, "1. Crates"]


@pytest.mark.parametrize(
    ("xml", "message"),
    [
        ('<page number="1" height="9">\n<text top="1">x</text>\n</page>', "cannot read"),
        ('<page number="1" height="9">\n</page>', "no text"),
    ],
)
def test_text_pdftohtml_should_not_give_is_refused(
    lrm: Callable[..., SimpleNamespace], home: Path, xml: str, message: str
) -> None:
    (home / "IEEE 1800-2023.pdf").write_text(xml)
    with pytest.raises(ValueError, match=message):
        lrm("show", "1")


@pytest.fixture(name="cut_short")
def fixture_cut_short(
    lrm: Callable[..., SimpleNamespace], program: Callable[[str, str], Path]
) -> Callable[..., SimpleNamespace]:
    program("pdftohtml", PDFTOHTML.replace("open(source).read()", "'<page'") + "sys.exit(1)")
    with pytest.raises(subprocess.CalledProcessError):
        lrm("show", "1")
    program("pdftohtml", PDFTOHTML)
    return lrm


def test_a_text_cut_short_by_a_failure_is_never_taken_for_the_standard(
    cut_short: Callable[..., SimpleNamespace],
) -> None:
    assert cut_short("show", "A.1").code == 0


def test_the_clauses_around_a_question_are_listed(lrm: Callable[..., SimpleNamespace]) -> None:
    result = lrm("related", "§1.1", "1.1", "--term", "lid", "--term", "box|word")
    assert (result.code, result.out) == (0, [
        "=== IEEE 1800-2023: 3 clauses to show whole and answer for",
        "§1 Boxes (above §1.1)",
        "§1.1 Lids (asked about)",
        "§1.1.1 Hinges (below §1.1)",
        "[lrm-related 1800-2023 from 1.1 need 1,1.1,1.1.1]",
    ])


def test_the_sisters_that_hold_no_term_are_left_to_be_weighed_by_title(
    lrm: Callable[..., SimpleNamespace], home: Path
) -> None:
    (home / "IEEE 1800-2023.pdf").write_text(
        pdf([["    1. Boxes", "    1.1 Lids", "    1.2 Hinges", "    1.3 Locks"]])
    )
    printed = lrm("related", "1.1", "--term", "lids", "--term", "boxes").out
    assert printed[-2] == (
        "--- sisters holding no term, to weigh by their titles: §1.2 Hinges; §1.3 Locks"
    )


@pytest.mark.parametrize(
    ("arguments", "expected"),
    [
        (["9", "--term", "lid", "--term", "box"], "§9: no such clause in IEEE 1800-2023; nothing"),
        (["1", "--term", "lid", "--term", "zebra"], "'zebra': no clause of IEEE 1800-2023 holds"),
        (["1", "--term", "lid", "--term", "lid"], "related needs two --term or more"),
    ],
)
def test_a_question_that_cannot_be_searched_for_is_refused(
    lrm: Callable[..., SimpleNamespace], arguments: list[str], expected: str
) -> None:
    result = lrm("related", *arguments)
    assert (result.code != 0, result.out, expected in result.err) == (True, [], True)
