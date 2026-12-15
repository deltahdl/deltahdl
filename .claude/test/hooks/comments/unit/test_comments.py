import pytest

import comments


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
