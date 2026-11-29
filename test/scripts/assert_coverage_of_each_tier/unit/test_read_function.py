from typing import Any

import pytest

from assert_coverage_of_each_tier import Branch, Function, read_function
from assert_coverage_of_each_tier.coverage_mapping import records

from .exports import (
    EXPANSION,
    LOAD,
    LOAD_BODY,
    PURE,
    ROOT,
    branch,
    function,
    library,
    mapping,
    record,
    region,
)

BODIES = frozenset({LOAD_BODY})
MACRO_USE = function(
    "_Z3Usev", ["src/m.h", "src/u.cpp"],
    [region((1, 1, 1, 9), 4, file_id=0),
     region((5, 1, 7, 2), 2, file_id=1),
     region((6, 3, 6, 9), 4, file_id=1, kind=EXPANSION, expanded=0)],
    [branch(1, 4, 4, 0, file_id=0)],
)
KEPT = library(MACRO_USE, LOAD, PURE)


def read(raw: dict[str, Any], kept: dict[int, bytes] | None = None) -> Function:
    function_read = read_function(raw, ROOT, BODIES, KEPT if kept is None else kept)
    if function_read is None:
        raise LookupError("the function was skipped")
    return function_read


def test_a_function_lives_in_the_file_no_expansion_expands() -> None:
    assert read(MACRO_USE).path == "src/u.cpp"


def test_a_functions_lines_come_from_its_own_files_regions() -> None:
    assert dict(read(MACRO_USE).lines) == {5: 2, 6: 4, 7: 2}


def test_a_functions_branches_keep_the_file_they_are_written_in() -> None:
    assert read(MACRO_USE).branches == (
        Branch("src/m.h", (1, 4), (1, 5), 4, 0, False, False),
    )


def test_a_side_the_library_maps_to_no_counter_is_folded() -> None:
    assert read(PURE, records(record(PURE["name"], mapping(
        PURE, [(False, True)],
    )))).branches[0].false_folded


def test_a_branch_the_library_maps_elsewhere_stops_the_judgement() -> None:
    with pytest.raises(ValueError, match="maps the branches of _Z3Usev"):
        read(MACRO_USE, records(record(MACRO_USE["name"], mapping(
            function("_Z3Usev", ["src/m.h"], [], [branch(2, 4, 4, 0)]),
        ))))


def test_a_functions_first_region_places_its_instantiations() -> None:
    assert read(MACRO_USE).first == (5, 1)


def test_a_body_the_sort_found_puts_the_function_outside() -> None:
    assert read(LOAD).reaches_outside


def test_a_body_the_sort_did_not_find_leaves_the_function_inside() -> None:
    assert not read(PURE).reaches_outside


def test_a_function_whose_files_are_all_expanded_is_skipped() -> None:
    assert read_function(function("_Z1fv", ["src/m.h"], [
        region((1, 1, 1, 9), 1, kind=EXPANSION, expanded=0),
    ]), ROOT, BODIES, KEPT) is None


def test_a_function_without_a_region_is_skipped() -> None:
    assert read_function(function("_Z1fv", ["src/a.cpp"], []), ROOT, BODIES,
                         KEPT) is None
