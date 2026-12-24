from assert_coverage_of_each_tier import (
    Branch,
    Function,
    Gap,
    annotation,
    bare_name,
    branch_gaps,
    line_gaps,
    tier_gaps,
    tier_size,
)


def function(
    lines: dict[int, int], branches: tuple[Branch, ...] = (),
    reaches_outside: bool = False,
) -> Function:
    return Function(
        name="_Z1fv", path="src/f.cpp", first=(1, 10), lines=lines,
        branches=branches, reaches_outside=reaches_outside,
    )


TRUE_ONLY = Branch("src/f.cpp", (2, 7), (2, 8), 3, 0, False, False)
FALSE_ONLY = Branch("src/f.cpp", (2, 7), (2, 8), 0, 3, False, False)
NEVER = Branch("src/f.h", (5, 9), (5, 12), 0, 0, False, False)
ALWAYS_FALSE = Branch("src/f.h", (5, 9), (5, 12), 0, 2, True, False)
INSIDE = function({1: 1, 2: 0}, (TRUE_ONLY,))
OUTSIDE = function({8: 0}, reaches_outside=True)
GROUPS = {("src/f.cpp", (1, 10)): [INSIDE], ("src/f.cpp", (8, 1)): [OUTSIDE]}


def test_a_local_functions_file_prefix_is_dropped() -> None:
    assert bare_name("src/a.cpp;_ZN12_GLOBAL__N_14PureEv") == (
        "_ZN12_GLOBAL__N_14PureEv"
    )


def test_an_older_colon_prefix_is_dropped() -> None:
    assert bare_name("a.cpp:_Z1fv") == "_Z1fv"


def test_a_line_no_instantiation_reaches_is_a_gap() -> None:
    assert line_gaps([function({1: 1, 2: 0, 3: 0}), function({2: 0, 3: 4})],
                     "unit") == [
        Gap("src/f.cpp", 2, 0, "line 2 of _Z1fv is reached by no unit test"),
    ]


def test_a_side_no_instantiation_takes_is_a_gap() -> None:
    assert branch_gaps([function({}, (TRUE_ONLY, NEVER)),
                        function({}, (FALSE_ONLY,))], "integration") == [
        Gap("src/f.h", 5, 9, "the condition at 5:9 in _Z1fv is never true "
            "under the integration tests"),
        Gap("src/f.h", 5, 9, "the condition at 5:9 in _Z1fv is never false "
            "under the integration tests"),
    ]


def test_a_folded_side_is_no_gap() -> None:
    assert not branch_gaps([function({}, (ALWAYS_FALSE,))], "unit")


def test_a_side_folded_only_in_some_instantiations_is_a_gap() -> None:
    assert branch_gaps([function({}, (ALWAYS_FALSE,)),
                        function({}, (NEVER,))], "unit") == [
        Gap("src/f.h", 5, 9, "the condition at 5:9 in _Z1fv is never true "
            "under the unit tests"),
    ]


def test_the_unit_tier_judges_the_functions_that_stay_inside() -> None:
    assert tier_gaps(GROUPS, "unit") == [
        Gap("src/f.cpp", 2, 0, "line 2 of _Z1fv is reached by no unit test"),
        Gap("src/f.cpp", 2, 7, "the condition at 2:7 in _Z1fv is never false "
            "under the unit tests"),
    ]


def test_the_integration_tier_judges_the_functions_that_reach_out() -> None:
    assert tier_gaps(GROUPS, "integration") == [
        Gap("src/f.cpp", 8, 0,
            "line 8 of _Z1fv is reached by no integration test"),
    ]


def test_the_e2e_tier_judges_every_function_the_report_lists() -> None:
    assert tier_gaps(GROUPS, "e2e") == [
        Gap("src/f.cpp", 2, 0, "line 2 of _Z1fv is reached by no e2e test"),
        Gap("src/f.cpp", 2, 7, "the condition at 2:7 in _Z1fv is never false "
            "under the e2e tests"),
        Gap("src/f.cpp", 8, 0, "line 8 of _Z1fv is reached by no e2e test"),
    ]


def test_a_tier_counts_its_groups() -> None:
    assert tier_size(GROUPS, "integration") == 1


def test_the_e2e_tier_counts_every_group() -> None:
    assert tier_size(GROUPS, "e2e") == 2


def test_a_line_gap_is_annotated_on_its_line() -> None:
    assert annotation(Gap("src/f.cpp", 2, 0, "m")) == (
        "::error file=src/f.cpp,line=2::m [src/f.cpp]"
    )


def test_a_branch_gap_is_annotated_on_its_column() -> None:
    assert annotation(Gap("src/f.h", 5, 9, "m")) == (
        "::error file=src/f.h,line=5,col=9::m [src/f.h]"
    )
