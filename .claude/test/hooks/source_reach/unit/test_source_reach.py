from pathlib import Path

import pytest

import source_reach
from source_reach import ANY, Reach

ROOT = Path("/work/repository")
ALL = {"src", "test/src", "lib/cpp"}


def reached(text: str, folder: str = ".") -> set[str]:
    return source_reach.reached(text, ROOT / folder, ROOT)


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("src", {"src"}),
        ("src/", {"src"}),
        ("./src/a.cpp", {"src/a.cpp"}),
        ("scripts/../src/a.cpp", {"src/a.cpp"}),
        ("test", {"test"}),
        ("lib", {"lib"}),
        ("lib/cpp/a.h", {"lib/cpp/a.h"}),
        ("test/src/unit", {"test/src/unit"}),
        ("test/scripts", set()),
        ("srcs", set()),
        ("README.md", set()),
        (".", set()),
        ("..", set()),
        ("/", set()),
        ("/src", set()),
        ("/work/repository/src/a.cpp", {"src/a.cpp"}),
        ("../repository/src/a.cpp", {"src/a.cpp"}),
        ("../../../../work/repository/src", {"src"}),
        ("../other/src/a.cpp", set()),
    ],
)
def test_a_plain_path_is_placed_from_the_current_folder(text: str, expected: set[str]) -> None:
    assert reached(text) == expected


@pytest.mark.parametrize(
    ("text", "folder", "expected"),
    [
        ("a.cpp", "src", {"src/a.cpp"}),
        ("../lib/cpp/b.h", "src", {"lib/cpp/b.h"}),
        ("a.cpp", "scripts", set()),
        ("src", "../../tmp", set()),
        ("../s*", "[s]", {"src"}),
        ("src", "../[r]epository", set()),
    ],
)
def test_a_path_is_placed_from_any_folder(text: str, folder: str, expected: set[str]) -> None:
    assert reached(text, folder) == expected


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("*", {"src", "test", "lib"}),
        ("s*", {"src"}),
        ("?rc", {"src"}),
        ("[st]rc", {"src"}),
        ("[!a]rc", {"src"}),
        ("[^a]rc", {"src"}),
        ("*/main.cpp", {"src/main.cpp"}),
        ("*/src/*.cpp", {"src/src/*.cpp", "test/src/*.cpp"}),
        ("te*/s*/a.cpp", {"test/src/a.cpp"}),
        ("/*/repository/src", {"src"}),
        ("src/*.cpp", {"src/*.cpp"}),
        ("*.log", set()),
        ("[!s]rc", set()),
        ("[^s]rc", set()),
        ("sr[", set()),
        ("????", {"test"}),
        ("test/*.md", set()),
        ("/tmp/*", set()),
        ("../*/src", {"src"}),
    ],
)
def test_a_pattern_reaches_what_it_can_stand_for(text: str, expected: set[str]) -> None:
    assert reached(text) == expected


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("{src,lib}/main.cpp", {"src/main.cpp"}),
        ("{src,lib/cpp}/*", {"src/*", "lib/cpp/*"}),
        ("{docs,{a,src}}/b", {"src/b"}),
        ("src/{a,b}.cpp", {"src/a.cpp", "src/b.cpp"}),
        ("s{r,}c", {"src"}),
        ("part{1..3}.log", set()),
        ("{1..3}", set()),
        ("{r..t}rc", {"src"}),
        ("{src}", set()),
        ("{src", set()),
        ("a{b,c}{b,c}{b,c}{b,c}{b,c}{b,c}{b,c}", set()),
        ("s{r,s}{b,c}{b,c}{b,c}{b,c}{b,c}{b,c}", {"src"}),
    ],
)
def test_braces_reach_what_each_of_their_words_can_stand_for(
    text: str, expected: set[str]
) -> None:
    assert reached(text) == expected


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("$D", ALL),
        ("$D/a.cpp", ALL),
        ("docs/$D/../../src", ALL),
        ("s$D", {"src"}),
        ("s?$D", {"src"}),
        ("src/$D.cpp", {"src"}),
        ("te$D", {"test/src"}),
        ("lib/${D}", {"lib/cpp"}),
        ("docs/$D", set()),
        ("srcs$D", set()),
        ("/work/repo$D", ALL),
        ("{docs,s$D}", {"src"}),
        ("{docs/$D,a}", set()),
        (f"src/{ANY}", {"src"}),
        (f"src/a/{ANY}", {"src/a"}),
        (f"docs/{ANY}", set()),
        (ANY, ALL),
    ],
)
def test_what_is_not_known_can_stand_for_anything(text: str, expected: set[str]) -> None:
    assert reached(text) == expected


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        (".", ALL),
        ("..", ALL),
        ("/", ALL),
        ("/work", ALL),
        ("/work/repository/", ALL),
        ("../r*", ALL),
        ("test", {"test"}),
        ("src", {"src"}),
        ("src/a.cpp", {"src/a.cpp"}),
        ("../other", set()),
        ("docs", set()),
    ],
)
def test_a_folder_taken_whole_reaches_every_source_folder_beneath_it(
    text: str, expected: set[str]
) -> None:
    assert source_reach.reached(text, ROOT, ROOT, Reach(whole=True)) == expected


@pytest.mark.parametrize(("text", "expected"), [("a", {"a"}), (".", {""}), ("../other", set())])
def test_the_folders_to_be_reached_may_be_given(text: str, expected: set[str]) -> None:
    assert source_reach.reached(text, ROOT, ROOT, Reach(True, sources=[[]])) == expected


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("SRC/Main.cpp", {"src/Main.cpp"}),
        ("../Repository/Lib/CPP", {"lib/cpp"}),
        ("S*", {"src"}),
        ("[S]rc", {"src"}),
        ("SR", set()),
    ],
)
def test_letter_case_is_passed_over_where_it_makes_no_difference(
    text: str, expected: set[str]
) -> None:
    found = [source_reach.reached(text, ROOT, ROOT, Reach(folds=folds)) for folds in (True, False)]
    assert found == [expected, set()]


@pytest.mark.parametrize(
    ("text", "folder", "expected"),
    [
        ("SRC/main.cpp", ".", {"src/main.cpp"}),
        ("Src/Main.cpp", ".", {"src/Main.cpp"}),
        ("a.cpp", "SRC", {"src/a.cpp"}),
        ("../WORK/SRC", ".", {"src"}),
        ("DOCS/a", ".", set()),
    ],
)
def test_the_disk_says_whether_letter_case_makes_a_difference(
    other_case: Path, text: str, folder: str, expected: set[str]
) -> None:
    assert source_reach.reached(text, other_case / folder, other_case) == expected


def test_a_disk_without_the_other_name_tells_the_letters_apart() -> None:
    assert not source_reach.passes_over_case(ROOT)


def test_a_name_without_letters_says_nothing_about_the_disk(tmp_path: Path) -> None:
    (tmp_path / "1").mkdir()
    assert not source_reach.passes_over_case(tmp_path / "1")


@pytest.mark.parametrize(("folder", "names", "expected"), [
    ("src", ["*.cpp"], True),
    ("src", ["*.CPP"], True),
    ("src", ["*.md", "in*"], True),
    ("src", ["*.md"], False),
    ("src/none", ["*.md"], True),
])
def test_a_folder_holds_a_name_beneath_it_or_may_when_it_is_not_there(
    folder: str, names: list[str], expected: bool, tmp_path: Path
) -> None:
    (tmp_path / "src/inner").mkdir(parents=True)
    (tmp_path / "src/inner/a.cpp").touch()
    assert source_reach.holds(tmp_path / folder, names) == expected
