import pytest

import test_readings

SEVEN = "module t; initial $display(7); endmodule"
CALL = 'TEST(Main, Prints) {{ EXPECT_EQ(Run({}), "7\\n"); }}\n'
TABLE = """constexpr Case kCases[] = {
    {"one", "module a;\\n"
            "endmodule\\n"},
    {"two", "module b;\\nendmodule : b\\n"},
};
"""
HELPER = """void ExpectEach(std::span<const Case> cases) {
  for (const Case& each : cases) EXPECT_TRUE(Runs(each));
}
"""
USES = "TEST(Main, Runs) {\n  ExpectEach(kCases);\n}\n"


def only(text: str) -> test_readings.Held:
    (held,) = test_readings.tests_of(text).values()
    return held


@pytest.mark.parametrize(
    ("literal", "expected"),
    [
        ('"module t; initial $display(7); endmodule"', {SEVEN}),
        ('"module t; initial "\n    "$display(7); endmodule\\n"', {SEVEN}),
        ('R"(\nmodule t;\n  initial $display(7);\nendmodule\n)"', {SEVEN}),
        ('R"sv(module t; initial $display(7); endmodule)sv"', {SEVEN}),
        ('"`define A 7\\nmodule t; endmodule"', {"`define A 7 module t; endmodule"}),
        ('"module t; endmodule : t"', {"module t; endmodule : t"}),
        ('"module t; " + body', set()),
        ('"a plain text"', set()),
        ("'\"', \"module t; endmodule\"", {"module t; endmodule"}),
        ("1'000, \"module t; endmodule\"", {"module t; endmodule"}),
    ],
)
def test_the_whole_designs_of_a_test_are_read_out_of_its_texts(
    literal: str, expected: set[str]
) -> None:
    assert only(CALL.format(literal)).designs() == expected


def test_a_test_holds_what_the_tables_and_helpers_it_names_hold() -> None:
    expected = {"module a; endmodule", "module b; endmodule : b"}
    assert only(TABLE + HELPER + USES).designs() == expected


def test_a_text_at_the_margin_of_a_raw_string_ends_no_test() -> None:
    text = CALL.format('R"(\nmodule t;\nendmodule\n)"') + USES
    assert test_readings.tests_of(text).keys() == {"Main.Prints", "Main.Runs"}


@pytest.mark.parametrize(
    ("before", "after", "same"),
    [
        ("Runs(each)", "Runs(\n      each)", True),
        ('"module a;\\n"\n            "endmodule\\n"', '"module a;\\nendmodule\\n"', True),
        ("Runs(each)", "Fails(each)", False),
        ("module b;", "module c;", False),
        ('"one"', '"first"', False),
    ],
)
def test_a_test_is_another_once_anything_it_reaches_differs(
    before: str, after: str, same: bool
) -> None:
    text = TABLE + HELPER + USES
    assert (only(text) == only(text.replace(before, after))) is same


@pytest.mark.parametrize("more", [
    "constexpr int kOther = 1;\n", "}  // namespace\n", "TEST(Other, Runs) {}\n",
])
def test_a_test_is_the_same_whatever_stands_beside_it(more: str) -> None:
    text = TABLE + HELPER + USES
    assert test_readings.tests_of(text + more)["Main.Runs"] == only(text)


def test_what_has_no_name_belongs_to_every_test() -> None:
    assert only("template <typename T>\n" + USES) != only(USES)


def test_two_definitions_of_one_name_are_both_reached() -> None:
    text = 'int F(int a) { return Run("x"); }\nint F(char a) { return Run("y"); }\n'
    assert only(text + "TEST(A, B) { F(1); }\n").said == {"x", "y"}


@pytest.mark.parametrize(
    ("said", "printed", "expected"),
    [
        ("7\\n", "7", True),
        ("7  \\n8\\n", "7\n8", True),
        ("7\\n", "8", False),
        ("a\\tb", "a\tb", True),
    ],
)
def test_the_printed_text_is_looked_for_as_it_is_read(
    said: str, printed: str, expected: bool
) -> None:
    assert only(f'TEST(A, B) {{ EXPECT_EQ(Run(), "{said}"); }}\n').prints(printed) is expected
