import math

import pytest

import lrm

CODE = '<fontspec id="0" size="14" family="AB+CourierNew" color="#000000"/>'
PROSE = '<fontspec id="1" size="15" family="AB+TimesNewRoman" color="#000000"/>'
NUMBERS = ["1", "1.1", "1.2", "1.2.1", "2", "2.1", "A"]
RED = '<fontspec id="2" size="14" family="AB+CourierNew,Bold" color="#ff0000"/>'


def run(left: int, text: str, kind: str = "plain", top: int = 100, height: int = 17) -> lrm.Run:
    return lrm.Run(top, left, 8 * len(text), height, text, kind)


def page(*lines: str, fonts: tuple[str, ...] = ()) -> str:
    texts = [
        f'<text top="{200 + 20 * row}" left="100" width="{8 * len(line)}" height="15"'
        f' font="1">{line}</text>'
        for row, line in enumerate(lines)
        if line
    ]
    head = '<page number="1" position="absolute" top="0" left="0" height="1000" width="900">'
    return "\n".join([head, *(f"\t{font}" for font in fonts), *texts, "</page>"])


@pytest.mark.parametrize(
    ("line", "expected"),
    [
        ("    3. Building blocks", ("3", "Building blocks")),
        ("    3.4 A  name ", ("3.4", "A  name")),
        ("    3.12.10 Deep", ("3.12.10", "Deep")),
        ("    Annex B", ("B", "Annex B")),
        ("    Annex B  ", ("B", "Annex B")),
        ("    B.2.1 Part", ("B.2.1", "Part")),
        ("    21.3.4.2  Reading a line", ("21.3.4.2", "Reading a line")),
        ("    7.  Wide", ("7", "Wide")),
        ("    H.10.3  Example 3", ("H.10.3", "Example 3")),
        ("3. At the margin", None),
        ("     3. Too deep", None),
        ("    3 No stop", None),
        ("    3.", None),
        ("    3.4", None),
        ("    Annex BB", None),
        ("    Annex B is named", None),
        ("    b.1 Small", None),
        ("", None),
    ],
)
def test_a_heading_is_known_by_its_number_and_its_indentation(
    line: str, expected: tuple[str, str] | None
) -> None:
    assert lrm.heading_of(line) == expected


@pytest.mark.parametrize(
    ("previous", "clause", "expected"),
    [
        (None, "1", True),
        (None, "2", False),
        (None, "A", False),
        ("1", "2", True),
        ("1", "1.1", True),
        ("1", "1.2", False),
        ("1", "3", False),
        ("1", "1", False),
        ("9", "10", True),
        ("1", "A", True),
        ("3.4", "3.5", True),
        ("3.4", "3.4.1", True),
        ("3.4", "4", True),
        ("3.4", "3.6", False),
        ("3.4", "5", False),
        ("3.4", "3.4.2", False),
        ("3.4.9", "3.4.10", True),
        ("3.4.9", "3.5", True),
        ("3.4.9", "4", True),
        ("3.4.9", "3.4", False),
        ("3.4.9", "3.5.1", False),
        ("3.4.9", "A", True),
        ("A", "A.1", True),
        ("A", "B", True),
        ("A.2.1", "B", True),
        ("A.2", "A.3", True),
        ("A", "C", False),
        ("B", "A", False),
        ("A.1", "2", False),
    ],
)
def test_a_heading_counts_only_where_it_comes_next(
    previous: str | None, clause: str, expected: bool
) -> None:
    assert lrm.follows(previous, clause) is expected


@pytest.mark.parametrize(
    ("written", "expected"),
    [
        ("6.18", "6.18"),
        ("§6.18", "6.18"),
        (" 6. ", "6"),
        ("Annex A", "A"),
        ("§Annex  A", "A"),
        ("A.2", "A.2"),
        ("Annex", "Annex"),
    ],
)
def test_a_clause_may_be_written_in_several_ways(written: str, expected: str) -> None:
    assert lrm.normalize(written) == expected


@pytest.mark.parametrize(
    ("count", "sizes"), [(0, [0]), (1, [1]), (180, [180]), (181, [180, 1]), (400, [180, 180, 40])]
)
def test_a_clause_is_cut_into_parts_that_hold_every_line(count: int, sizes: list[int]) -> None:
    assert [len(part) for part in lrm.parts_of([str(number) for number in range(count)])] == sizes


def test_the_parts_of_a_clause_keep_its_order() -> None:
    lines = [str(number) for number in range(400)]
    assert sum(lrm.parts_of(lines), []) == lines


@pytest.mark.parametrize(
    ("number", "expected"), [(0, None), (5, "1"), (9, "1"), (10, "2"), (19, "2"), (20, None)]
)
def test_a_line_belongs_to_the_clause_it_stands_in(number: int, expected: str | None) -> None:
    assert (
        lrm.clause_at({"1": {"start": 5, "end": 10}, "2": {"start": 10, "end": 20}}, number)
        == expected
    )


@pytest.mark.parametrize(
    ("family", "color", "kind"),
    [
        ("AB+CourierNew,Bold", "ff0000", "literal"),
        ("AB+TimesNewRoman", "e01010", "literal"),
        ("AB+CourierNew", "000000", "code"),
        ("DejaVuSansMono", "0000ff", "code"),
        ("AB+TimesNewRoman", "000000", "plain"),
        ("AB+TimesNewRoman", "0000ff", "plain"),
        ("AB+TimesNewRoman", "b0b0b0", "plain"),
        ("AB+TimesNewRoman", "ff8000", "plain"),
    ],
)
def test_a_font_is_known_by_its_colour_and_family(family: str, color: str, kind: str) -> None:
    assert lrm.font_kind(family, color) == kind


def test_a_run_takes_its_font_and_its_text_without_markup() -> None:
    xml = page(fonts=(CODE, RED)).replace("</page>", "\n".join([
        '<text top="5" left="6" width="7" height="8" font="2"><b>[ &amp; ]</b></text>',
        '<text top="9" left="1" width="2" height="3" font="0">'
        '<a href="x.html#1">\uf0e1V\uf0f1</a></text>',
    ]))
    assert lrm.read_runs(xml) == [
        lrm.Page(
            1000,
            [lrm.Run(5, 6, 7, 8, "[ & ]", "literal"), lrm.Run(9, 1, 2, 3, "\u27e8V\u27e9", "code")],
        )
    ]


@pytest.mark.parametrize(
    "xml",
    [
        '<text top="5" left="6" width="7" height="8" font="0">x</text>',
        page(fonts=(CODE,)) + '\n<text top="5" left="6" font="0">x</text>',
        '<page number="1">',
    ],
)
def test_a_line_pdftohtml_should_not_give_is_refused(xml: str) -> None:
    with pytest.raises(ValueError, match="cannot read"):
        lrm.read_runs(xml)


def test_a_run_of_a_font_never_described_is_refused() -> None:
    with pytest.raises(KeyError):
        lrm.read_runs(page("x"))


def test_runs_on_one_baseline_make_one_line_in_order() -> None:
    first, red = run(100, "packed_dimension"), run(300, "[", "literal", 102, 15)
    raised = run(228, "24", top=97, height=13)
    below = run(100, "next", top=122)
    assert lrm.lines_of([below, red, raised, first]) == [[first, raised, red], [below]]


def test_a_cell_of_a_table_does_not_join_the_row_below() -> None:
    code = run(100, "logic a;", "code", 620, 17)
    cell, after = run(476, "and", top=622, height=15), run(476, "schedules", top=637, height=15)
    assert lrm.lines_of([after, cell, code]) == [[code, cell], [after]]


@pytest.mark.parametrize(
    ("runs", "expected"),
    [
        (
            [run(100, "x ::= "), run(148, "[ $", "literal", 102, 15), run(172, " y ")],
            "    x ::= `[ $` y",
        ),
        ([run(100, "The "), run(132, "int", "code"), run(156, " type")], "    The `int` type"),
        ([run(100, "int x;", "code"), run(156, "y;", "code")], "    int x; y;"),
        ([run(100, "int x;", "code"), run(172, "y;", "code")], "    int x;   y;"),
        ([run(100, "a"), run(108, "`", "code"), run(116, "b")], "    a`` ` ``b"),
        ([run(100, "w"), run(108, "i", top=109, height=13), run(116, " w")], "    w_i w"),
        ([run(100, "x"), run(108, "n-1", top=95, height=13), run(132, "+1")], "    x^(n-1)+1"),
        ([run(100, "x"), run(108, "6", top=95, height=13), run(116, "Note")], "    x^6 Note"),
        ([run(100, "w"), run(108, "j", top=109, height=13), run(116, "k")], "    w_j k"),
        ([run(100, "a"), run(124, "b")], "    a  b"),
        ([run(100, "ab"), run(110, "c")], "    abc"),
        ([run(100, "ab "), run(124, "c")], "    ab c"),
        ([run(100, "abc"), run(90, "d")], "    abc d"),
        ([run(132, "x"), run(140, "  ")], "        x"),
        ([run(60, "x")], "x"),
        ([run(100, "x", "literal"), run(108, "y", "literal")], "    `xy`"),
    ],
)
def test_a_line_keeps_what_its_type_says(runs: list[lrm.Run], expected: str) -> None:
    assert lrm.line_text(runs, 100, 8.0) == expected


@pytest.mark.parametrize(
    ("mark", "text", "expected"),
    [
        ("", " x ", " x "),
        ("literal", "  ", "  "),
        ("literal", " a b ", " `a b` "),
        ("literal", "`define", "`` `define ``"),
        ("raised", "24", "^24"),
        ("raised", "®", "^®"),
        ("raised", "7, 8", "^(7, 8)"),
        ("lowered", "i ", "_i "),
    ],
)
def test_a_mark_wraps_the_words_of_a_run(mark: str, text: str, expected: str) -> None:
    assert lrm.rendered(mark, text) == expected


def test_what_every_page_repeats_at_its_edges_is_furniture() -> None:
    pages = [
        lrm.Page(
            1000,
            [
                run(100, "IEEE Std", top=40),
                run(100, f"Clause {number}", top=500),
                run(100, str(number), top=950),
            ],
        )
        for number in range(1, 9)
    ]
    pages[0].runs.append(run(100, "IEEE Std 1800-2005 was", top=300))
    pages[1].runs.append(run(100, "  ", top=700))
    pages[2].runs.append(run(100, "1800", top=20))
    pages[3].runs.append(run(100, "4", top=900))
    assert [[lrm.words_of(line) for line in lines] for lines in lrm.body_of(pages)][:4] == [
        ["IEEE Std 1800-2005 was", "Clause 1"],
        ["Clause 2", ""],
        ["Clause 3"],
        ["Clause 4", "4"],
    ]


def test_what_is_written_once_is_no_furniture() -> None:
    pages = [lrm.Page(1000, [run(100, "Title", top=40), run(100, "1", top=950)])]
    assert lrm.furniture_edges([(page.height, lrm.lines_of(page.runs)) for page in pages]) == (
        -math.inf,
        math.inf,
    )


def test_the_text_is_laid_out_page_by_page() -> None:
    xml = "\n".join([page("one", "two", "", "three", fonts=(PROSE,)), page("four")])
    assert lrm.layout(xml).split("\n") == [
        "    one",
        "    two",
        "",
        "    three",
        "\f",
        "    four",
        "\f",
        "",
    ]


def test_a_pdf_with_no_text_is_refused() -> None:
    with pytest.raises(ValueError, match="no text"):
        lrm.layout(page(fonts=(PROSE,)))


@pytest.mark.parametrize(
    ("lines", "pages"), [(["a", "\f", "b", "\f"], [1, 1, 2, 2]), ([], []), (["a"], [1])]
)
def test_each_line_knows_its_page(lines: list[str], pages: list[int]) -> None:
    assert lrm.page_numbers(lines) == pages


def test_blank_lines_in_a_row_are_shown_as_one(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(lrm, "read_lines", lambda doc: ["    a", "", "  ", "    b", "", ""])
    assert lrm.own_lines("1800-2023", {"start": 0, "end": 6}) == [("a", 1), ("", 1), ("b", 1)]


def test_a_reason_is_declared_on_one_line(capsys: pytest.CaptureFixture[str]) -> None:
    code = lrm.work_none("  only a\n rename ")
    assert (code, capsys.readouterr().out.splitlines()[-1]) == (0, "[lrm-work-none] only a rename")


def test_a_reason_is_given_back_as_the_commit_must_carry_it(
    capsys: pytest.CaptureFixture[str],
) -> None:
    lrm.work_none("a rename")
    assert "'No clause: a rename'" in capsys.readouterr().out


@pytest.mark.parametrize("reason", ["", " \n "])
def test_an_empty_reason_declares_nothing(capsys: pytest.CaptureFixture[str], reason: str) -> None:
    code = lrm.work_none(reason)
    assert (code, capsys.readouterr().out) == (1, "")


INDEX = {
    clause: {
        "title": f"Title {clause}",
        "children": [other for other in NUMBERS if other.startswith(f"{clause}.")],
    }
    for clause in NUMBERS
}


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("as 1.1 says (see 1.2.1), and in Clause 2", {"1.1", "1.2.1", "2"}),
        ("Boxes. 1.2 and Annex A, 2.1; 1.3", {"1.2", "A", "2.1"}),
        ("a delay of `(1.1)` and #1.2 or of 1.10", set()),
        ("Syntax 1-1 (excerpt from Annex A) with Table 2.1", set()),
        ("in 1.1.1.1 and Table 1.2", set()),
        ("Annex 1.1, Clause 1.2, at 2.1 [1.2.1]", {"1.1", "1.2", "2.1", "1.2.1"}),
    ],
)
def test_the_clauses_a_text_names_are_found(text: str, expected: set[str]) -> None:
    assert lrm.named_in(text, INDEX) == expected


def related(asked: list[str], **texts: str) -> dict[str, str]:
    given = {clause.replace("_", ".").lstrip("c"): text for clause, text in texts.items()}
    return lrm.relations(
        INDEX, {clause: given.get(clause, "") for clause in NUMBERS}, asked, ["lid", "box"]
    )


@pytest.mark.parametrize(
    ("asked", "texts", "expected"),
    [
        (["1.2"], {}, {"1": "above §1.2", "1.2": "asked about", "1.2.1": "below §1.2"}),
        (["2.1"], {"c2_1": "see 1.1"}, {
            "1.1": "named by §2.1", "2": "above §2.1", "2.1": "asked about",
        }),
        (["2.1"], {"A": "see 2.1"}, {
            "2": "above §2.1", "2.1": "asked about", "A": "names §2.1",
        }),
        (["2.1"], {"A": "see Clause 2", "c1_1": "a lid, see Clause 2"}, {
            "1.1": "names §2, above §2.1", "2": "above §2.1", "2.1": "asked about",
        }),
        (["1.1"], {"c1_2": "A LID", "c1_2_1": "a box", "c2": "a lid"}, {
            "1": "above §1.1",
            "1.1": "asked about",
            "1.2": "sister of §1.1 holding a term",
            "1.2.1": "cousin of §1.1 holding a term",
        }),
        (["1.2.1"], {"c1_1": "a box", "c2_1": "a box"}, {
            "1": "above §1.2.1",
            "1.1": "cousin of §1.2.1 holding a term",
            "1.2": "above §1.2.1",
            "1.2.1": "asked about",
        }),
        (["A"], {"c2": "a lid", "c2_1": "a lid on a box"}, {
            "2.1": "holds every term", "A": "asked about",
        }),
        (["A", "2"], {}, {"2": "asked about", "2.1": "below §2", "A": "asked about"}),
    ],
)
def test_the_clauses_around_a_question_are_listed_in_the_standards_order(
    asked: list[str], texts: dict[str, str], expected: dict[str, str]
) -> None:
    assert list(related(asked, **texts).items()) == list(expected.items())
