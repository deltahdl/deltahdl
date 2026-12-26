import pytest

import git_diffs


@pytest.mark.parametrize(
    ("line", "name"),
    [
        ("+++ b/a.cpp", "a.cpp"),
        ("+++ b/b/a.cpp", "b/a.cpp"),
        ("+++ b/a b.cpp\t", "a b.cpp"),
        ('+++ "b/na\\303\\257ve.cpp"', "na\u00efve.cpp"),
        ('+++ "b/a\\"b.cpp"', 'a"b.cpp'),
        ('+++ "b/a\\\\b.cpp"', "a\\b.cpp"),
        ('+++ "b/a\\tb.cpp"', "a\tb.cpp"),
        ('+++ "b/a\\nb.cpp"', "a\nb.cpp"),
        ('+++ "b/\\303\\274 \\"x\\".cpp"\t', '\u00fc "x".cpp'),
    ],
)
def test_what_a_file_gains_is_listed_under_its_own_name(line: str, name: str) -> None:
    diff = f"{line}\n@@ -1 +1,2 @@\n-a\n+b\n+c\n@@ -5,0 +7 @@ int F()\n+d\n"
    assert git_diffs.added_lines(diff) == ({name: {1, 2, 7}}, {name: ["b", "c", "d"]})


def test_a_file_that_is_gone_gains_nothing() -> None:
    assert git_diffs.added_lines("--- a/a.cpp\n+++ /dev/null\n@@ -1 +0,0 @@\n-a\n") == ({}, {})


def test_a_place_in_a_diff_that_cannot_be_read_raises() -> None:
    with pytest.raises(
        RuntimeError,
        match="^git diff printed '@@ somewhere @@', a place judge_run.py does not read$",
    ):
        git_diffs.added_lines("+++ b/a.cpp\n@@ somewhere @@\n")


@pytest.mark.parametrize(
    ("changes", "expected"),
    [
        ("", "src/a.cpp"),
        ("M\0src/a.cpp\0", "src/a.cpp"),
        ("D\0src/a.cpp\0", None),
        ("R087\0src/a.cpp\0src/b.cpp\0", "src/b.cpp"),
        ("R087\0src/a.cpp\0src/a\tb\n.cpp\0", "src/a\tb\n.cpp"),
        ("D\0src/b.cpp\0R100\0src/c.cpp\0src/d.cpp\0", "src/a.cpp"),
        ("R100\0src/c.cpp\0src/a.cpp\0", "src/a.cpp"),
        ("R100\0src/c.cpp\0src/d.cpp\0D\0src/a.cpp\0", None),
    ],
)
def test_a_file_is_followed_to_the_name_it_has_now(changes: str, expected: str | None) -> None:
    assert git_diffs.moved_path("src/a.cpp", changes) == expected


@pytest.mark.parametrize(
    ("diff", "expected"),
    [
        ("", 5),
        ("@@ -4,0 +5,2 @@\n+a\n+b\n", 7),
        ("@@ -5,0 +6,2 @@\n+a\n+b\n", 5),
        ("@@ -1,3 +0,0 @@\n-a\n-b\n-c\n", 2),
        ("@@ -5 +5 @@\n-a\n+b\n", None),
        ("@@ -4,2 +4 @@\n-a\n-b\n+c\n", None),
        ("@@ -4 +4,3 @@\n-a\n+b\n+c\n+d\n", 7),
        ("@@ -6 +6,9 @@\n-a\n+b\n", 5),
        ("@@ -1 +1,2 @@\n-a\n+b\n+c\n@@ -3,2 +4,0 @@\n-d\n-e\n@@ -9 +8 @@\n-f\n+g\n", 4),
    ],
)
def test_a_line_is_followed_to_the_number_it_has_now(diff: str, expected: int | None) -> None:
    assert git_diffs.moved_line(5, diff) == expected
