from assert_coverage_of_each_tier.outside_calls import (
    bodies_reaching_outside,
    clang_query,
    relative_to,
)

ROOT = "/w/deltahdl"


def binds_here(path: str, line: int, column: int) -> str:
    return f'{path}:{line}:{column}: note: "body" binds here\n'


def test_the_query_prints_diagnostics_naming_each_body() -> None:
    assert clang_query().splitlines()[:2] == [
        "set output diag", "set bind-root false",
    ]


def test_the_query_matches_a_call_to_a_named_function() -> None:
    assert 'callExpr(callee(functionDecl(hasAnyName("::access", ' in (
        clang_query()
    )


def test_the_query_names_the_program_starting_functions() -> None:
    assert '"::posix_spawnp", "::system"' in clang_query()


def test_the_query_names_the_library_loading_functions() -> None:
    assert '"::dlmopen", "::dlopen"' in clang_query()


def test_the_query_names_the_socket_functions() -> None:
    assert '"::bind", "::connect", "::socket"' in clang_query()


def test_the_query_matches_a_file_stream_built_from_arguments() -> None:
    assert (
        'ofClass(hasAnyName("::std::basic_fstream", "::std::basic_ifstream", '
        '"::std::basic_ofstream", "::std::filesystem::directory_iterator", '
        '"::std::filesystem::recursive_directory_iterator")))), '
        "unless(argumentCountIs(0)))"
    ) in clang_query()


def test_the_query_matches_opening_a_file_stream_or_buffer() -> None:
    assert (
        'cxxMethodDecl(hasName("open"), ofClass(hasAnyName('
        '"::std::basic_fstream", "::std::basic_ifstream", '
        '"::std::basic_ofstream", "::std::basic_filebuf"))))'
    ) in clang_query()


def test_the_query_binds_the_body_of_the_enclosing_callable() -> None:
    assert clang_query().endswith(
        'isExpansionInFileMatching("/src/"), '
        'forCallable(functionDecl(hasBody(compoundStmt().bind("body")))))\n'
    )


def test_a_path_under_the_root_is_made_relative() -> None:
    assert relative_to(ROOT + "/", ROOT + "/src/a.cpp") == "src/a.cpp"


def test_a_path_through_a_parent_directory_is_normalized() -> None:
    assert relative_to(ROOT, ROOT + "/src/parser/../common/x.h") == (
        "src/common/x.h"
    )


def test_a_path_outside_the_root_is_kept() -> None:
    assert relative_to(ROOT, "/usr/include/stdio.h") == "/usr/include/stdio.h"


def test_each_binding_gives_the_position_of_a_body() -> None:
    assert bodies_reaching_outside(ROOT, [
        "Match #1:\n",
        binds_here(ROOT + "/src/a.cpp", 12, 30),
        "   12 | bool Load() {\n",
        binds_here(ROOT + "/src/a.cpp", 12, 30),
        binds_here(ROOT + "/src/b.h", 4, 1),
        "2 matches.\n",
    ]) == {("src/a.cpp", 12, 30), ("src/b.h", 4, 1)}
