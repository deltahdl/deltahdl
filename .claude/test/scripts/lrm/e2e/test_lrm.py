from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace

import pytest

PAGES = [
    ["Contents", "    1. Boxes ..... 2", "    1.1 Lids ..... 2", "    2. Keys ..... 3"],
    [
        "IEEE Std 1800-2023",
        "",
        "    1. Boxes",
        "",
        "    A box holds things.",
        "",
        "    1.1 Lids",
        "    A lid closes a box.",
        "",
        "Copyright \\251 2026 Nobody",
    ],
    [
        "IEEE Std 1800-2023",
        "",
        "    2. Keys",
        "    A key opens a lid.",
        "    Annex A",
        "    A.1 Words",
        "    A word.",
    ],
]


def pdf(pages: list[list[str]]) -> str:
    kids = " ".join(f"{4 + 2 * number} 0 R" for number in range(len(pages)))
    objects = [
        "<< /Type /Catalog /Pages 2 0 R >>",
        f"<< /Type /Pages /Kids [{kids}] /Count {len(pages)} >>",
        "<< /Type /Font /Subtype /Type1 /BaseFont /Courier /Encoding /WinAnsiEncoding >>",
    ]
    for number, lines in enumerate(pages):
        drawn = " ".join(
            f"1 0 0 1 {50 + 6 * (len(line) - len(line.lstrip()))} {750 - 12 * row} Tm"
            f" ({line.strip()}) Tj"
            for row, line in enumerate(lines)
        )
        objects += [
            (
                f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents {5 + 2 * number} 0"
                " R /Resources << /Font << /F1 3 0 R >> >> >>"
            ),
            f"<< /Length {len(drawn) + 17} >>\nstream\nBT /F1 10 Tf {drawn} ET\nendstream",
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


def test_a_clause_of_a_real_pdf_is_shown(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("show", "1.1").out == [
        "=== IEEE 1800-2023 §1.1 Lids (part 1 of 1)",
        "1.1 Lids",
        "A lid closes a box.",
        "[lrm-read 1800-2023 1.1 part 1/1 lines 2]",
    ]


def test_a_real_pdf_is_searched(lrm: Callable[..., SimpleNamespace]) -> None:
    assert lrm("search", "lid").out == [
        "§1.1: 1.1 Lids",
        "§1.1: A lid closes a box.",
        "§2: A key opens a lid.",
    ]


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
