from assert_coverage_of_each_tier import (
    Branch,
    Function,
    Totals,
    disagreements,
    file_totals,
    group_instantiations,
    group_totals,
    reported_totals,
)

from .exports import A_CPP

TAKEN_TRUE = Branch("src/t.h", (4, 7), (4, 8), 1, 0, False, False)
FALSE_FOLDED = Branch("src/t.h", (4, 7), (4, 8), 1, 0, False, True)


def instantiation(
    lines: dict[int, int], branches: tuple[Branch, ...] = (),
    first: tuple[int, int] = (3, 14),
) -> Function:
    return Function(
        name="_Z1fIiEvv", path="src/t.h", first=first, lines=lines,
        branches=branches, reaches_outside=False,
    )


INT = instantiation({3: 1, 4: 0}, (TAKEN_TRUE,))
CHAR = instantiation({3: 0, 4: 0, 5: 0})
OTHER = instantiation({9: 2}, first=(9, 1))


def test_instantiations_of_one_definition_share_a_group() -> None:
    assert group_instantiations([INT, CHAR, OTHER]) == {
        ("src/t.h", (3, 14)): [INT, CHAR], ("src/t.h", (9, 1)): [OTHER],
    }


def test_a_group_counts_what_its_best_instantiation_counts() -> None:
    assert group_totals([INT, CHAR]) == Totals(3, 1, 2, 1)


def test_a_folded_side_is_not_counted() -> None:
    assert group_totals([instantiation({3: 1}, (FALSE_FOLDED,))]) == (
        Totals(1, 1, 1, 1)
    )


def test_a_files_totals_add_its_groups() -> None:
    assert file_totals(group_instantiations([INT, CHAR, OTHER])) == {
        "src/t.h": Totals(4, 2, 2, 1),
    }


def test_the_report_gives_each_files_line_and_branch_totals() -> None:
    assert reported_totals(A_CPP) == Totals(6, 3, 2, 1)


def test_totals_that_agree_raise_nothing() -> None:
    assert not disagreements(
        {"src/t.h": Totals(4, 2, 2, 1)}, {"src/t.h": Totals(4, 2, 2, 1)},
    )


def test_totals_that_differ_are_annotated_on_the_file() -> None:
    assert disagreements(
        {"src/t.h": Totals(4, 2, 2, 1)}, {"src/t.h": Totals(4, 2, 4, 1)},
    ) == [
        "::error file=src/t.h::llvm-cov counts 4 lines (2 covered) and 2 "
        "branch outcomes (1 taken), but this script counts 4 lines (2 "
        "covered) and 4 branch outcomes (1 taken)",
    ]


def test_a_reported_file_with_no_function_counts_as_empty() -> None:
    assert disagreements({"src/e.h": Totals(1, 0, 0, 0)}, {}) == [
        "::error file=src/e.h::llvm-cov counts 1 lines (0 covered) and 0 "
        "branch outcomes (0 taken), but this script counts 0 lines (0 "
        "covered) and 0 branch outcomes (0 taken)",
    ]
