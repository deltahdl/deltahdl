import pytest

import comments

KEPT_HEADERS = [
    "vpi_user.h",
    "sv_vpi_user.h",
    "vpi_compatibility.h",
    "svdpi.h",
    "svdpi_src.h",
    "svdpi_sv31a.h",
]


@pytest.mark.parametrize(("path", "text", "expected"), [
    ("a.cpp", "int a;\nint b; // why\n", {2}),
    ("a.cpp", "int a; // why", {1}),
    ("a.cpp", "/* one\ntwo */ int a;\n", {1, 2}),
    ("a.cpp", "/* never closed\n", {1, 2}),
    ("a.cpp", 'auto a = "// no";\n', set()),
    ("a.cpp", 'auto a = "a // no";\n', set()),
    ("a.cpp", 'auto a = "\\"// no";\n', set()),
    ("a.cpp", 'auto a = "open\n// why\n', {2}),
    ("a.cpp", 'auto a = "open', set()),
    ("a.cpp", 'auto a = R"(// no)"; // why\n', {1}),
    ("a.cpp", 'auto a = R"x(// no)" // no)x";\n', set()),
    ("a.cpp", 'auto a = R"(// no\n', set()),
    ("a.cpp", 'auto a = u8R"(" // no)";\n', set()),
    ("a.cpp", 'auto a = VAR"("; // why\n', {1}),
    ("a.cpp", 'auto a = R"x', set()),
    ("a.cpp", "auto a = '\"'; // why\n", {1}),
    ("a.cpp", "auto a = 1'000; // why\n", {1}),
    ("a.cpp", "} // namespace delta\n", set()),
    ("a.sv", "logic a = 'x; // why\n", {1}),
    ("a.py", "#!/usr/bin/env python3\na = '# no'  # why\n", {2}),
    ("a.sh", "#!/bin/bash\n# why\necho '# no' a#b\necho a # why\n", {2, 4}),
    ("CMakeLists.txt", "# why\n", {1}),
    ("a.yml", "key: value\n", set()),
    ("README.md", "# A title\n", set()),
])
def test_the_lines_holding_a_comment_are_found(path: str, text: str, expected: set[int]) -> None:
    assert comments.comment_lines(path, text) == expected


@pytest.mark.parametrize("text", ["a = (\n", "if a:\n  b\n c\n"])
def test_python_that_cannot_be_read_is_an_error(text: str) -> None:
    with pytest.raises(comments.Unreadable):
        comments.comment_lines("a.py", text)


@pytest.mark.parametrize("name", KEPT_HEADERS)
def test_a_header_kept_as_its_standard_gives_it_may_hold_comments(name: str) -> None:
    assert not comments.problems(f"src/{name}", "// why\n", {1})


@pytest.mark.parametrize(
    "path",
    [
        "src/a.h",
        "test/a.h",
        "lib/a.h",
        "scripts/a.py",
        "etc/a.yml",
        ".github/actions/a/action.yml",
        "CMakeLists.txt",
        ".github/workflows/deltahdl.yml",
    ],
)
def test_every_folder_that_takes_no_comments_is_watched(path: str) -> None:
    comment = "// why\n" if path.endswith(".h") else "# why\n"
    assert comments.problems(path, comment, {1})


@pytest.mark.parametrize(("path", "content", "added", "expected"), [
    ("src/a.cpp", "int a;\n// why\n", {2}, "adds comments on line(s) 2;"),
    ("scripts/a.py", "a = (\n", {1}, "cannot be read for comments"),
    ("src/a.cpp", "int a;\n// why\n", {1}, ""),
    ("src/simulator/vpi_user.h", "// why\n", {1}, ""),
    ("test/src/e2e/source_text_comments_only.sv", "// why\n", {1}, ""),
    ("README.md", "// why\n", {1}, ""),
    ("CMakeLists.txt", "# why\n", {1}, "adds comments on line(s) 1;"),
])
def test_an_added_comment_is_reported(
    path: str, content: str, added: set[int], expected: str
) -> None:
    assert expected in "".join(comments.problems(path, content, added))


@pytest.mark.parametrize(("path", "content", "added", "reported"), [
    ("src/a.cpp", "// why\n", {1}, True), ("README.md", "// why\n", {1}, False),
])
def test_only_a_watched_file_is_read_for_comments(
    path: str, content: str, added: set[int], reported: bool
) -> None:
    assert bool(comments.problems(path, content, added)) is reported
