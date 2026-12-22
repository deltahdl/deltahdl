import re

import pytest

import cpp_bodies

SOURCE = """namespace delta {

class Box {
 public:
  int Size() const {
    return size_;
  }
  int size_ = 0;
};

int Count(int a) {
  // one way out
  if (a) {
    return 1;
  }

  do while (a) {
    --a;
  }
  return 2;
}

static const int kTable[] = {
  1,
};
int total = 0;
}
"""


@pytest.mark.parametrize(
    ("line", "expected"),
    [
        ("int Count(int a) {", "Count"),
        ("void Box::Fill(int a) {", "Fill"),
        ("  std::vector<int> *Make(", "Make"),
        ("int Count(int a);", None),
        ("return Count(a)", None),
        ("  } else if (a) {", None),
        ("  do while (a) {", None),
        ("int total = 0", None),
    ],
)
def test_a_line_that_starts_a_function_names_it(line: str, expected: str | None) -> None:
    assert cpp_bodies.header_name(line) == expected


@pytest.mark.parametrize(
    ("number", "expected"),
    [
        (5, "Size"),
        (6, "Size"),
        (7, "Size"),
        (8, ""),
        (11, "Count"),
        (12, "Count"),
        (14, "Count"),
        (15, "Count"),
        (16, "Count"),
        (18, "Count"),
        (20, "Count"),
        (21, "Count"),
        (24, None),
        (26, None),
        (99, None),
        (2, None),
    ],
)
def test_the_function_around_a_line_is_found_by_its_indentation(
    number: int, expected: str | None
) -> None:
    assert cpp_bodies.enclosing_function(SOURCE, number) == expected


def test_what_stands_at_the_margin_inside_a_function_does_not_end_it() -> None:
    assert (
        cpp_bodies.enclosing_function("int Count(int a) {\n#ifdef A\n// why\n  a;\n}\n", 4)
        == "Count"
    )


def test_a_line_with_only_blank_ones_above_is_in_no_function() -> None:
    assert cpp_bodies.enclosing_function("\n\n", 2) is None


@pytest.mark.parametrize(("source", "number", "expected"), [
    ("int Count(\n    int a) {\n  return 1;\n}\n", 3, True),
    ("int Count(\n    int a) {\n  return 1;\n}\n", 2, True),
    ("int Count(\n    int a) {\n  return 1;\n}\n", 4, True),
    ("int Count(\n    int a) {\n  return 1;\n}\n\n", 5, False),
    ("int\nCount(int a)\n{\n  a;\n}\n", 4, True),
    ("int Count(int a) {\n  if (a) {\n  }\nint b;\n}\n", 4, True),
    ("int Other(\n    int a) {\n  return Count(1);\n}\n", 3, False),
    ("int Other() {\n  if (Count(1)) {\n    a;\n  }\n}\n", 3, False),
    ("int Other() {\n  } else if (Count(1)) {\n    a;\n  }\n}\n", 3, False),
    ("int Count(int a);\n\nint Other() {\n  a;\n}\n", 2, False),
    ("int Count(int a);\n\nint Other() {\n  a;\n}\n", 4, False),
    ("class Box {\n  int a;\n  int Count(int a);\n};\n", 2, False),
    ("namespace {\n\nint Other() { return Count(1); }\n}\n", 2, False),
    ("// int Count(int a) {\n\nint b;\n", 2, False),
    ("/* int Count(int a) {\n */\nint b;\n", 3, False),
    ("#define A int Count(int a) {\n\nint b;\n", 2, False),
    ("int Count(int a) {\n  b = \"}\";\n  c = '}';\n  a;\n}\n", 4, True),
    ("}\nint Count(int a)\n{\n  a;\n}\n", 4, True),
    ("int Count(int a) {\n  return 1;\n} int Other() {\n  a;\n}\n", 3, True),
    ("int Count(int a) {\n  return 1;\n} int Other() {\n  a;\n}\n", 4, False),
])
def test_a_line_is_tied_to_a_function_only_when_its_body_spans_the_line(
    source: str, number: int, expected: bool
) -> None:
    assert cpp_bodies.encloses(source, number, re.compile(r"\bCount\s*\(")) is expected


def test_the_bodies_of_a_file_are_found_once_however_many_lines_are_asked_about() -> None:
    cpp_bodies.open_bodies.cache_clear()
    for number in (1, 2, 3):
        cpp_bodies.encloses("int Count(int a) {\n  return 1;\n}\n", number, re.compile("Count"))
    assert cpp_bodies.open_bodies.cache_info().misses == 1
