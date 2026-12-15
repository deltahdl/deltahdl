from collections.abc import Collection

import pytest

import mechanical


def inside(body: str) -> str:
    return "int F(int p) {\n" + body + "\n}\n"


def found(old: str, new: str, kept: Collection[str] = ()) -> list[str]:
    return mechanical.difference_problems(old, new, "a.cpp", lambda name: name in kept)


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("int a;\n", "int a;\n"),
        ("int a;\n", "int\n  a ;\n"),
        ("// one two\nint a;\n", "//  one   two\nint a;\n"),
        ("int a;\n", "#include <vector>\nint a;\n"),
        ("#include <vector>\nint a;\n", "int a;\n"),
        ("#define A \\\n  1\n", "#define A 1\n"),
        ("int é;\n", "int  é;\n"),
        (inside("int a = 1; return a;"), inside("int b = 1; return b;")),
        (inside("auto [a, c] = G(); return a;"), inside("auto [b, c] = G(); return b;")),
        (inside("auto& [c, a] = G(); return a;"), inside("auto& [c, b] = G(); return b;")),
        (inside("Type a(1); return a;"), inside("Type b(1); return b;")),
        (inside("{ int a = 1; G(a); } return p;"), inside("{ int b = 1; G(b); } return p;")),
        (
            "namespace n {\n" + inside("int a = 1; return a;") + "}\n",
            "namespace n {\n" + inside("int b = 1; return b;") + "}\n",
        ),
        ("int F() { int a = 1; return a;", "int F() { int b = 1; return b;"),
        ("int x{1 << 2};\n", "int x{1U << 2};\n"),
        (inside("int a = 1; return a + x.a + N::a;"), inside("int b = 1; return b + x.a + N::a;")),
        (inside("return p << 1;"), inside("return p << 1U;")),
        (inside("return 1 & p;"), inside("return 1u & p;")),
        (inside("return p & 1;"), inside("return static_cast<unsigned>(p) & 1;")),
        (inside("return 1 | (p);"), inside("return 1 | static_cast<std::uint32_t>((p));")),
        (inside('return G("a");'), inside("return G('a');")),
        (inside('return G("\'");'), inside("return G('\\'');")),
        (inside('return G("\\"");'), inside("return G('\"');")),
        (inside('return G("\\n");'), inside("return G('\\n');")),
        ("int F() { return 1; }\nint G() { return 1; }\n", "int G() { return 1; }\n"),
        ("struct S { int a; };\nint G();\n", "int G();\n"),
        ("enum class E { kA };\nint G();\n", "int G();\n"),
        ("namespace n {\nint F() { return 1; }\nint b;\n}\n", "namespace n {\nint b;\n}\n"),
        ('extern "C" {\nint F() { return 1; }\nint b;\n}\n', 'extern "C" {\nint b;\n}\n'),
        ("int a[2];\nint b;\n", "int b;\n"),
        ("int a{2};\nint b;\n", "int b;\n"),
        ("int a = 2;\nint b;\n", "int b;\n"),
        ("int a;\nint b;\n", "int b;\n"),
        ("enum struct E { kA };\nint G();\n", "int G();\n"),
        (inside("return 1L << p;"), inside("return 1UL << p;")),
        ("TEST(A, B) { EXPECT_EQ(1, 1); }\nint b;\n", "int b;\n"),
    ],
)
def test_a_mechanical_change_is_explained(old: str, new: str) -> None:
    assert found(old, new) == []


@pytest.mark.parametrize(
    ("old", "new", "expected"),
    [
        ("int a;\n", "int a;\nint b;\n", "a.cpp:1: adds int b ;"),
        ("", "int b;\n", "a.cpp:1: adds int b ;"),
        ("// one\nint a;\n", "// two\nint a;\n", "a.cpp:1: changes // one into // two"),
        (
            "#define A 1\nint a;\n",
            "#define A 2\nint a;\n",
            "a.cpp:1: changes #define A 1 into #define A 2",
        ),
        (inside("return p & 1;"), inside("return G<unsigned>(p) & 1;"), "adds G < unsigned > ("),
        ("int a; b c;\n", "c;\n", "removes tokens that are not whole definitions"),
        ("int a;\n", "int a;\nint b; int c; int d;\n", "a.cpp:1: adds int b ; int c ; int d"),
        ("int a;\n", "int a = 1 + 2;\n", "a.cpp:1: adds = 1 + 2"),
        ("int a = 1;\n", "int a = G(1);\n", "a.cpp:1: adds G ("),
        (inside("return p;"), inside("return 1 + 2;"), "a.cpp:2: changes p into 1 + 2"),
        (inside("return p + 1;"), inside("return p - 1;"), "a.cpp:2: changes + into -"),
        (inside("return 1;"), inside("return 2;"), "a.cpp:2: changes 1 into 2"),
        (inside("return 1U;"), inside("return 1UL;"), "a.cpp:2: changes 1U into 1UL"),
        (inside("return 1;"), inside("return 2U;"), "a.cpp:2: changes 1 into 2U"),
        (
            inside("return p + 1;"),
            inside("return p + 1U;"),
            "adds a U suffix to 1, which is not an operand of a bitwise or shift operator",
        ),
        (inside('return G("ab");'), inside("return G('a');"), "changes \"ab\" into 'a'"),
        (inside('return G(L"a");'), inside("return G('a');"), "changes L\"a\" into 'a'"),
        (
            inside("return p + 1;"),
            inside("return static_cast<unsigned>(p) + 1;"),
            "adds static_cast < unsigned > (",
        ),
        (
            inside("return p & 1;"),
            inside("return static_cast<Type>(p) & 1;"),
            "adds static_cast < Type > (",
        ),
        (inside("return p & 1;"), inside("return static_cast(p) & 1;"), "adds static_cast ("),
        (
            inside("return p & 1;"),
            inside("return static_cast<unsigned> p & 1;"),
            "adds static_cast < unsigned >",
        ),
        (
            inside("return p & 1;"),
            inside("return static_cast<unsigned p & 1;"),
            "adds static_cast < unsigned",
        ),
        ("int a;", "int a; static_cast", "adds static_cast"),
        ("int a;", "int a; static_cast<unsigned>(", "adds static_cast < unsigned > ("),
        (
            "int a;\n",
            "int b;\n",
            "a.cpp:1: renames a to b outside any function, so it is not a local name",
        ),
        (
            inside("int a = 1; return a + a;"),
            inside("int b = 1; return b + a;"),
            "renames a to b in only some of its uses in the function",
        ),
        (
            inside("int a = 1; int b = 2; return a;"),
            inside("int b = 1; int b = 2; return b;"),
            "renames a to b, a name the function already uses",
        ),
        (
            inside("return G();"),
            inside("return H();"),
            "renames G to H, but the function does not declare G",
        ),
        (
            inside("return x.a;"),
            inside("return x.b;"),
            "renames a to b where it names a member or a qualified name",
        ),
        (
            inside("return G[a, c];"),
            inside("return G[b, c];"),
            "renames a to b, but the function does not declare a",
        ),
        (
            inside("G(); return 1;"),
            inside("return 1;"),
            "a.cpp:2: removes code inside a function or type, not a whole definition",
        ),
        (
            "struct S { int a; int b; };\n",
            "struct S { int a; };\n",
            "removes code inside a function or type, not a whole definition",
        ),
        ("int a = 1;\n", "int a;\n", "removes tokens that are not whole definitions"),
        (
            "int F() { return 1; }\nint G();\n",
            "int G();\n",
            "removes F, whose name still occurs elsewhere in the repository",
        ),
        (
            "namespace { int a; }\nint G();\n",
            "int G();\n",
            "removes a definition whose name cannot be read",
        ),
        (
            "struct { int a; };\nint G();\n",
            "int G();\n",
            "removes a definition whose name cannot be read",
        ),
        (
            "int operator+(S a);\nint G();\n",
            "int G();\n",
            "removes a definition whose name cannot be read",
        ),
        ("(1);\nint G();\n", "int G();\n", "removes a definition whose name cannot be read"),
        (";\nint G();\n", "int G();\n", "removes a definition whose name cannot be read"),
        (
            "static_assert;\nint G();\n",
            "int G();\n",
            "removes a definition whose name cannot be read",
        ),
    ],
)
def test_any_other_change_is_named(old: str, new: str, expected: str) -> None:
    assert expected in "\n".join(found(old, new, kept={"F"}))


@pytest.mark.parametrize(
    ("text", "kept", "expected"),
    [
        ("int F() { return 1; }\n", set(), []),
        ("static int F() { return 1; }\n", {"F"}, []),
        ("namespace { int F() { return 1; } }\n", {"F"}, []),
        ("struct F;\n", {"F"}, []),
        ("using namespace std;\n", {"std"}, []),
        ("TEST(A, B) { EXPECT_EQ(1, 1); }\n", {"A", "B"}, []),
        ("#define A 1\n// why\n", {"A"}, []),
        (
            "namespace n { int F() { return 1; } }\n",
            {"F"},
            [
                "a.cpp:1: the commit deletes the file, which defines F, a name a C++ file it keeps"
                " still uses"
            ],
        ),
        (
            "namespace n { int a; }\n",
            {"a"},
            [
                "a.cpp:1: the commit deletes the file, which defines a, a name a C++ file it keeps"
                " still uses"
            ],
        ),
        (
            "int S::F() { return 1; }\n",
            {"S"},
            [
                "a.cpp:1: the commit deletes the file, which defines S, a name a C++ file it keeps"
                " still uses"
            ],
        ),
        (
            "int S<int>::F() { return 1; }\n",
            {"F"},
            [
                "a.cpp:1: the commit deletes the file, which holds a definition whose name cannot"
                " be read"
            ],
        ),
        (
            "::F() { return 1; }\n",
            {"F"},
            [
                "a.cpp:1: the commit deletes the file, which holds a definition whose name cannot"
                " be read"
            ],
        ),
        (
            "int operator+(S a);\n",
            set(),
            [
                "a.cpp:1: the commit deletes the file, which holds a definition whose name cannot"
                " be read"
            ],
        ),
        (
            "int a",
            set(),
            [
                "a.cpp:1: the commit deletes the file, which holds tokens that are not whole"
                " definitions"
            ],
        ),
        (
            "int a;\n",
            {"a.cpp"},
            ["a.cpp: the commit deletes the file, but a file it keeps still names a.cpp"],
        ),
    ],
)
def test_a_whole_file_may_go_only_when_nothing_kept_names_it(
    text: str, kept: set[str], expected: list[str]
) -> None:
    assert (
        mechanical.deletion_problems("a.cpp", text, lambda name, *paths: name in kept) == expected
    )


@pytest.mark.parametrize(
    ("old", "new", "expected"),
    [
        ("add(x\n  a.cpp\n  b.cpp\n)\n", "add(x\n  b.cpp\n)\n", []),
        ("add(x\n  a\n)\n", "add(x\n)\n", []),
        ("add_unit(a)\nadd_unit(b)\n", "add_unit(b)\n", []),
        ("add(x\n  sub/c.cpp\n)\n", "add(x\n)\n", []),
        (
            "add(x\n  sub/c\n)\n",
            "add(x\n)\n",
            [
                "src/CMakeLists.txt:2: removes 'sub/c', which names more than files the commit"
                " deletes"
            ],
        ),
        (
            "add(x\n  b.cpp\n)\n",
            "add(x\n)\n",
            [
                "src/CMakeLists.txt:2: removes 'b.cpp', which names more than files the commit"
                " deletes"
            ],
        ),
        (
            "add(x)\n\n",
            "add(x)\n",
            ["src/CMakeLists.txt:2: removes '', which names more than files the commit deletes"],
        ),
        (
            "add(x)\n",
            "add(x)\nadd(y)\n",
            ["src/CMakeLists.txt:2: changes or adds add(y), not only a line naming a deleted file"],
        ),
    ],
)
def test_a_build_line_may_go_only_with_the_files_it_names(
    old: str, new: str, expected: list[str]
) -> None:
    assert (
        mechanical.build_line_problems(
            "src/CMakeLists.txt", old, new, {"src/a.cpp", "src/sub/c.cpp"}
        )
        == expected
    )


@pytest.mark.parametrize(
    "name",
    [
        "unsigned",
        "unsigned int",
        "unsigned long",
        "unsigned long long",
        "unsigned short",
        "unsigned char",
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "size_t",
        "std::uint8_t",
        "std::uint16_t",
        "std::uint32_t",
        "std::uint64_t",
        "std::size_t",
        "PLI_UINT16",
        "PLI_UINT32",
        "PLI_UINT64",
        "PLI_UBYTE8",
    ],
)
def test_a_cast_to_any_unsigned_type_is_mechanical(name: str) -> None:
    assert found(inside("return p & 1;"), inside(f"return static_cast<{name}>(p) & 1;")) == []


@pytest.mark.parametrize(
    "kind",
    [
        "auto",
        "std::vector<int>",
        "Type&",
        "Type&&",
        "Type*",
        "Type",
        "bool",
        "char",
        "double",
        "float",
        "int",
        "long",
        "short",
        "signed",
        "unsigned",
    ],
)
def test_a_local_name_of_any_type_may_be_renamed(kind: str) -> None:
    assert found(inside(f"{kind} a = G(); return a;"), inside(f"{kind} b = G(); return b;")) == []


@pytest.mark.parametrize("operator", ["<<", ">>", "&", "|", "^", "<<=", ">>=", "&=", "|=", "^="])
def test_a_suffix_beside_any_bitwise_operator_is_mechanical(operator: str) -> None:
    assert found(inside(f"p {operator} 1;"), inside(f"p {operator} 1U;")) == []


@pytest.mark.parametrize("macro", ["TEST", "TEST_F", "TEST_P"])
def test_a_test_may_go_whatever_else_uses_its_macro(macro: str) -> None:
    assert found(f"{macro}(A, B) {{ EXPECT_EQ(1, 1); }}\nint b;\n", "int b;\n", kept={macro}) == []


def test_tokens_that_define_nothing_have_no_name() -> None:
    assert mechanical.defined_name(mechanical.tokens("int a")) is None


def test_the_definition_that_is_removed_may_be_any_of_several_alike() -> None:
    old = "int F() { return 1; }\nint G() { return 1; }\nint H() { return 1; }\n"
    assert found(old, "int F() { return 1; }\nint H() { return 1; }\n", kept={"H"}) == []
