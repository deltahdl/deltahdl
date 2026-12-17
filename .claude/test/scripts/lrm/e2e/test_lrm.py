from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace

import pytest

Line = str | list[tuple[str, str]]
PAGES: list[list[Line]] = [
    ["Contents", "    1. Boxes ..... 2", "    1.1 Lids ..... 2", "    2. Keys ..... 3"],
    [
        "",
        "    1. Boxes",
        "",
        "    A box holds things.",
        "",
        "    1.1 Lids",
        "    A lid closes a box.",
    ],
    [
        "    2. Keys",
        [("    A key opens a ", "times"), ("lid", "red"), (".", "times"), ("1", "raised")],
        [("    The ", "times"), ("first()", "courier"), (" method", "times")],
        "    Annex A",
        "    A.1 Words",
        "    A word.",
    ],
]
STYLES = {
    "courier": ("/F1", 10, "0 0 0", 0),
    "times": ("/F2", 10, "0 0 0", 0),
    "red": ("/F3", 10, "1 0 0", 0),
    "raised": ("/F2", 6, "0 0 0", 4),
}
FONTS = ["Courier", "Times-Roman", "Courier-Bold"]
TIMES = {
    " ": 250, ".": 250, "1": 500, "A": 722, "T": 611, "a": 444, "d": 500, "e": 444, "h": 500,
    "k": 500, "m": 778, "n": 500, "o": 500, "p": 500, "s": 389, "t": 278, "y": 500,
}


def advance(words: str, style: str) -> float:
    font, size, _, _ = STYLES[style]
    if font == "/F2":
        return sum(TIMES[letter] for letter in words) * size / 1000
    return 0.6 * size * len(words)


def drawn(x: float, y: int, line: Line) -> str:
    segments = [(line, "courier")] if isinstance(line, str) else line
    x += 6 * (len(segments[0][0]) - len(segments[0][0].lstrip()))
    shown = []
    for number, (words, style) in enumerate(segments):
        words = words.lstrip() if number == 0 else words
        font, size, colour, rise = STYLES[style]
        shown.append(f"1 0 0 1 {x:.2f} {y + rise} Tm {font} {size} Tf {colour} rg ({words}) Tj")
        x += advance(words, style)
    return " ".join(shown)


def pdf(pages: list[list[Line]]) -> str:
    kids = " ".join(f"{3 + len(FONTS) + 2 * number} 0 R" for number in range(len(pages)))
    objects = [
        "<< /Type /Catalog /Pages 2 0 R >>",
        f"<< /Type /Pages /Kids [{kids}] /Count {len(pages)} >>",
        *(
            f"<< /Type /Font /Subtype /Type1 /BaseFont /{font} /Encoding /WinAnsiEncoding >>"
            for font in FONTS
        ),
    ]
    fonts = " ".join(f"/F{number} {2 + number} 0 R" for number in range(1, len(FONTS) + 1))
    for number, lines in enumerate(pages, 1):
        texts = [drawn(50, 760, "IEEE Std 1800-2023"), drawn(300, 40, str(number))]
        texts += [drawn(50, 700 - 12 * row, line) for row, line in enumerate(lines) if line]
        stream = f"BT {' '.join(texts)} ET"
        objects += [
            (
                "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents"
                f" {4 + len(FONTS) + 2 * (number - 1)} 0 R /Resources << /Font << {fonts} >> >> >>"
            ),
            f"<< /Length {len(stream)} >>\nstream\n{stream}\nendstream",
        ]
    text, places = "%PDF-1.4\n", []
    for number, body in enumerate(objects, 1):
        places.append(len(text))
        text += f"{number} 0 obj\n{body}\nendobj\n"
    table = "".join(f"{place:010} 00000 n \n" for place in places)
    size = len(objects) + 1
    return (
        f"{text}xref\n0 {size}\n0000000000 65535 f \n{table}trailer\n<< /Size {size} /Root 1 0 R"
        f" >>\nstartxref\n{len(text)}\n%%EOF\n"
    )


@pytest.fixture(name="lrm")
def fixture_lrm(
    start: Callable[..., SimpleNamespace], tmp_path: Path
) -> Callable[..., SimpleNamespace]:
    (tmp_path / "IEEE 1800-2023.pdf").write_text(pdf(PAGES))

    def run(*arguments: str) -> SimpleNamespace:
        return start("lrm.py", *arguments, HOME=str(tmp_path))

    return run


def test_a_clause_of_a_real_pdf_is_shown(
    lrm: Callable[..., SimpleNamespace], tmp_path: Path
) -> None:
    assert lrm("show", "1.1").out == [
        "=== IEEE 1800-2023 §1.1 Lids (part 1 of 1)",
        "1.1 Lids",
        "A lid closes a box.",
        f"--- read from PDF page 2 of {tmp_path}/IEEE 1800-2023.pdf: `x` is boldface red or"
        " constant-width there, ^x raised, _x lowered",
        "[lrm-read 1800-2023 1.1 part 1/1 lines 2]",
    ]


def test_a_real_pdf_is_searched(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("search", "lid").out == [
        "§1.1: 1.1 Lids",
        "§1.1: A lid closes a box.",
        "§2: A key opens a `lid`.^1",
    ]


def test_constant_width_type_in_prose_is_marked(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("search", "method").out == ["§2: The `first()` method"]


def test_the_page_furniture_of_a_real_pdf_is_left_out(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("search", "IEEE|^ *[0-9]+$").out == []


def test_a_clause_a_real_pdf_holds_can_be_declared(lrm: Callable[..., SimpleNamespace]) -> None:
    result = lrm("work", "2", "Annex A")
    assert (result.code, result.out[-1]) == (0, "[lrm-work 1800-2023 2,A]")


def test_a_clause_a_real_pdf_does_not_hold_fails(lrm: Callable[..., SimpleNamespace]) -> None:
    result = lrm("show", "3")
    assert (result.code, result.err) == (1, "§3: no such clause in IEEE 1800-2023.\n")


def test_a_pdf_that_is_not_there_fails(
    start: Callable[..., SimpleNamespace], tmp_path: Path
) -> None:
    result = start("lrm.py", "show", "1", HOME=str(tmp_path))
    assert (result.code, result.out) == (1, [])
