import pytest

import design_tests


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("// Shown by Main.Returns\nmodule top; endmodule\n", [("Main.Returns", "")]),
        ("// Shown by A.B\n// Shown by C.D\n", [("A.B", ""), ("C.D", "")]),
        ("// Shown by A.DISABLED_B, left to #70\n", [("A.DISABLED_B", "70")]),
        ("// Shown by Main\n", []),
        ("// Shown by A.B, some day\n", []),
        ("module top; endmodule // Shown by A.B\n", []),
    ],
)
def test_a_design_names_each_of_its_tests_in_a_line_of_its_own(
    text: str, expected: list[tuple[str, str]]
) -> None:
    assert design_tests.MARK.findall(text) == expected


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("TEST(Main, Returns) {", [("Main", "Returns")]),
        ("TEST_F(Main,\n       Returns) {", [("Main", "Returns")]),
        ("TEST_P(Main, DISABLED_Returns) {", [("Main", "DISABLED_Returns")]),
        ("INSTANTIATE_TEST_SUITE_P(\n    Every, Main,", []),
    ],
)
def test_a_test_is_read_with_its_suite(text: str, expected: list[tuple[str, str]]) -> None:
    assert design_tests.TEST.findall(text) == expected
