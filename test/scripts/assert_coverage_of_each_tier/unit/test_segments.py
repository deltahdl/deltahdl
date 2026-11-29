from assert_coverage_of_each_tier.segments import (
    GAP_REGION,
    SKIPPED_REGION,
    Region,
    Segment,
    build_segments,
    line_counts,
)

EXPANSION_REGION = 1


def code(ls: int, cs: int, le: int, ce: int, count: int) -> Region:
    return Region((ls, cs), (le, ce), count, 0)


def skipped(ls: int, cs: int, le: int, ce: int) -> Region:
    return Region((ls, cs), (le, ce), 0, SKIPPED_REGION)


def expansion(ls: int, cs: int, le: int, ce: int, count: int) -> Region:
    return Region((ls, cs), (le, ce), count, EXPANSION_REGION)


def entry(line: int, count: int) -> Segment:
    return Segment(line, count, True, True, False)


def resume(line: int, count: int) -> Segment:
    return Segment(line, count, True, False, False)


def skip(line: int, is_entry: bool = False) -> Segment:
    return Segment(line, 0, False, is_entry, False)


def test_regions_over_one_area_are_combined_into_one_segment() -> None:
    assert build_segments(
        [code(1, 1, 2, 2, 1), code(1, 1, 2, 2, 2), code(1, 1, 2, 2, 3)],
    ) == [entry(1, 6), skip(2)]


def test_a_skipped_region_has_no_count() -> None:
    assert build_segments(
        [code(1, 1, 5, 5, 1), skipped(5, 1, 5, 5)],
    ) == [entry(1, 1), skip(5, True), skip(5)]


def test_regions_ending_after_their_parent_close_in_order() -> None:
    assert build_segments([
        code(1, 1, 9, 9, 1), code(1, 1, 3, 5, 1), code(3, 5, 5, 4, 1),
        code(3, 5, 7, 3, 0), code(7, 3, 9, 2, 0), code(7, 7, 9, 7, 0),
    ]) == [
        entry(1, 1), entry(3, 1), resume(5, 0), entry(7, 0), entry(7, 0),
        resume(9, 0), resume(9, 1), skip(9),
    ]


def test_regions_completed_at_one_place_take_the_last_count() -> None:
    assert build_segments([
        code(2, 1, 18, 2, 1), code(8, 10, 14, 6, 0), code(8, 12, 14, 6, 0),
        code(9, 1, 14, 6, 1), code(11, 13, 11, 14, 2),
    ]) == [
        entry(2, 1), entry(8, 0), entry(8, 0), entry(9, 1), entry(11, 2),
        resume(11, 1), skip(18),
    ]


def test_a_closing_segment_with_the_count_in_force_is_not_emitted() -> None:
    assert build_segments(
        [code(1, 1, 4, 4, 1), code(2, 2, 5, 5, 1), code(3, 3, 6, 6, 1)],
    ) == [entry(1, 1), entry(2, 1), entry(3, 1), resume(4, 1), skip(6)]


def test_no_closing_segment_starts_where_a_new_region_starts() -> None:
    assert build_segments([
        code(1, 1, 6, 5, 1), code(2, 2, 6, 5, 1), code(3, 3, 6, 5, 1),
        code(6, 5, 7, 7, 1),
    ]) == [entry(1, 1), entry(2, 1), entry(3, 1), entry(6, 1), skip(7)]


def test_zero_length_regions_alone_give_one_skipped_entry() -> None:
    assert build_segments([
        code(1, 1, 1, 1, 1), code(1, 1, 1, 1, 2), code(1, 1, 1, 1, 1),
        code(1, 1, 1, 1, 2), code(1, 1, 1, 1, 1),
    ]) == [skip(1, True)]


def test_a_zero_length_region_at_the_end_hands_back_to_its_parent() -> None:
    assert build_segments(
        [code(1, 1, 5, 5, 1), code(3, 3, 3, 3, 2)],
    ) == [entry(1, 1), skip(3, True), resume(3, 1), skip(5)]


def test_a_sandwiched_zero_length_region_takes_its_parents_count() -> None:
    assert build_segments([
        code(1, 5, 4, 4, 2), code(1, 9, 1, 50, 1), code(2, 7, 2, 34, 1),
        code(3, 5, 3, 21, 1), code(3, 21, 3, 21, 1), code(4, 12, 4, 17, 1),
    ]) == [
        entry(1, 2), entry(1, 1), resume(1, 2), entry(2, 1), resume(2, 2),
        entry(3, 1), entry(3, 2), skip(4), entry(4, 1), skip(4),
    ]


def test_the_last_completed_region_hands_back_to_its_parent() -> None:
    assert build_segments([
        code(1, 1, 8, 8, 1), code(2, 2, 5, 5, 2), code(3, 3, 4, 4, 3),
        code(6, 6, 7, 7, 4),
    ]) == [
        entry(1, 1), entry(2, 2), entry(3, 3), resume(4, 2), resume(5, 1),
        entry(6, 4), resume(7, 1), skip(8),
    ]


def test_a_region_after_the_outermost_ends_starts_afresh() -> None:
    assert build_segments([
        code(1, 1, 9, 9, 30), code(1, 1, 4, 7, 20), code(5, 8, 9, 1, 10),
        code(10, 10, 11, 11, 0),
    ]) == [
        entry(1, 20), resume(4, 30), entry(5, 10), resume(9, 30), skip(9),
        entry(10, 0), skip(11),
    ]


def test_an_uncovered_function_gives_a_zero_entry() -> None:
    assert build_segments(
        [code(1, 2, 3, 4, 0)],
    ) == [entry(1, 0), skip(3)]


def test_nested_regions_over_one_area_are_summed() -> None:
    assert build_segments(
        [code(1, 1, 9, 9, 10), code(3, 3, 4, 4, 20), code(3, 3, 4, 4, 30)],
    ) == [entry(1, 10), entry(3, 50), resume(4, 10), skip(9)]


def test_a_combined_count_is_restored_after_a_nested_region() -> None:
    assert build_segments(
        [code(1, 1, 9, 9, 10), code(1, 1, 9, 9, 20), code(3, 3, 5, 5, 40)],
    ) == [entry(1, 30), entry(3, 40), resume(5, 30), skip(9)]


def test_an_expansion_over_a_code_region_adds_nothing_to_it() -> None:
    assert build_segments([
        code(1, 1, 9, 9, 10), code(3, 3, 4, 4, 20), expansion(3, 3, 4, 4, 20),
    ]) == [entry(1, 10), entry(3, 20), resume(4, 10), skip(9)]


def test_expansions_alone_over_one_area_are_summed() -> None:
    assert build_segments([
        code(1, 1, 5, 5, 2), expansion(3, 1, 3, 5, 3),
        expansion(3, 1, 3, 5, 7),
    ]) == [entry(1, 2), entry(3, 10), resume(3, 2), skip(5)]


def test_a_gap_region_starts_a_gap_segment_that_is_no_entry() -> None:
    assert build_segments([
        code(1, 1, 5, 2, 1), Region((2, 10), (3, 3), 0, GAP_REGION),
        code(3, 3, 4, 8, 0),
    ])[1] == Segment(2, 0, True, False, True)


def test_a_gap_carries_its_line_and_lends_its_count_to_the_next() -> None:
    assert line_counts(build_segments([
        code(1, 1, 5, 2, 1), Region((2, 10), (3, 3), 0, GAP_REGION),
        code(3, 3, 4, 8, 0),
    ])) == {1: 1, 2: 1, 3: 0, 4: 0, 5: 1}


def test_lines_take_the_counts_llvm_cov_gives_them() -> None:
    assert line_counts(build_segments([
        code(1, 1, 9, 9, 30), skipped(1, 3, 1, 8), code(1, 1, 4, 7, 20),
        skipped(4, 1, 4, 20), code(5, 8, 9, 1, 10), skipped(10, 1, 12, 20),
        code(10, 10, 11, 11, 0),
    ])) == {1: 20, 2: 20, 3: 20, 5: 30, 6: 10, 7: 10, 8: 10, 9: 10, 10: 0,
            11: 0}


def test_no_segments_give_no_lines() -> None:
    assert not line_counts([])
