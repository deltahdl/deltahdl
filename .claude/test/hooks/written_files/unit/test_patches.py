from pathlib import Path

import pytest

import written_files

ROOT = Path("/repository")
MAIN = "src/main.cpp"
SPACED = "src/with space.cpp"
ACCENT = "src/na\u00efve.cpp"
ESCAPED = r"src/na\303\257ve.cpp"
WHEN = "2025-12-25 19:00:00.000000000 -0700"
OLD_WHEN = "Thu Dec 25 19:00:00 2025"


def changed(*lines: str) -> list[str]:
    patch = "\n".join(lines)
    return written_files.written_scope_paths(f"git apply <<'EOF'\n{patch}\nEOF", ROOT, ROOT)


@pytest.mark.parametrize(
    ("header", "expected"),
    [
        (f"--- a/{MAIN}\t{WHEN}", [MAIN]),
        (f"+++ b/{MAIN}\t{WHEN}", [MAIN]),
        (f"*** a/{MAIN}\t{OLD_WHEN}", [MAIN]),
        (f"--- a/{MAIN} {OLD_WHEN}", [MAIN, f"{MAIN} {OLD_WHEN}"]),
        (f"--- a/{SPACED}\t", [SPACED]),
        (f"+++ b/{SPACED}\t{WHEN}", [SPACED]),
        (f"+++ b/{SPACED}", ["src/with", SPACED]),
        (f"Index: {MAIN}", [MAIN]),
    ],
)
def test_a_name_is_read_apart_from_the_time_behind_it(header: str, expected: list[str]) -> None:
    assert changed(header) == expected


@pytest.mark.parametrize(
    ("header", "expected"),
    [
        (f"diff --git a/{MAIN} b/{MAIN}", MAIN),
        (f"diff --git a/{SPACED} b/{SPACED}", SPACED),
        (f"diff --git old/{SPACED} new/{SPACED}", SPACED),
        (f"diff --git {SPACED} {SPACED}", SPACED),
        (f'diff --git "a/{ESCAPED}" "b/{ESCAPED}"', ACCENT),
        (f'diff --git a/README.md "b/{ESCAPED}"', ACCENT),
        (f'diff --git "a/{ESCAPED}" b/README.md', ACCENT),
    ],
)
def test_the_first_line_of_a_patch_is_enough_to_name_its_file(header: str, expected: str) -> None:
    assert changed(header) == [expected]


@pytest.mark.parametrize(
    "line",
    [
        '--- "a/{}"',
        '+++ "b/{}"\t',
        f'*** "a/{{}}"\t{OLD_WHEN}',
        'Index: "{}"',
        'rename from "{}"',
        'rename to "{}"',
        'copy from "{}"',
        'copy to "{}"',
    ],
)
@pytest.mark.parametrize(
    ("written", "name"),
    [
        (ESCAPED, ACCENT),
        (r"src/a\"b.cpp", 'src/a"b.cpp'),
        (r"src/a\\b.cpp", "src/a\\b.cpp"),
        (r"src/a\tb.cpp", "src/a\tb.cpp"),
        ('src/\u00fc\\"b.cpp', 'src/\u00fc"b.cpp'),
    ],
)
def test_a_name_in_quotes_is_read_as_the_file_it_stands_for(
    line: str, written: str, name: str
) -> None:
    assert changed(line.format(written)) == [name]


@pytest.mark.parametrize(
    "line",
    [
        f"--- a/README.md\t{WHEN}",
        f"--- /dev/null\t{OLD_WHEN}",
        "diff --git a/a note.md b/a note.md",
        r'diff --git "a/na\303\257ve.md" "b/na\303\257ve.md"',
        "Index: README.md",
        "*** 1,3 ****",
        f" --- a/{MAIN}",
        r'--- "\"',
    ],
)
def test_a_line_that_names_no_source_file_names_nothing(line: str) -> None:
    assert changed("--- a/README.md", "+++ b/README.md", line) == []
