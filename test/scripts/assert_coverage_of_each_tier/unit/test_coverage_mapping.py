import pytest

from assert_coverage_of_each_tier.coverage_mapping import (
    COVFUN,
    MappedBranch,
    is_dummy,
    mapped_branches,
    mapping_of,
    name_ref,
    records,
    section_contents,
)

from .exports import elf, record, uleb

REAL = uleb(1, 0, 0, 1, 5, 1, 1, 0, 9)
OTHER_REAL = uleb(1, 0, 0, 1, 5, 2, 1, 0, 9)
DUMMY = uleb(1, 0, 0, 1, 0, 1, 1, 0, 9)
BRANCH = 4 << 3
FILE = "/w/deltahdl/src/a.cpp"


def test_a_named_section_is_read_padded_to_eight_bytes() -> None:
    assert section_contents(elf({b"__a": b"xyz", COVFUN: b"abc"}), b"__a") == (
        b"xyz" + bytes(5)
    )


def test_a_file_that_is_not_elf_stops_the_judgement() -> None:
    with pytest.raises(ValueError, match="not a little-endian 64-bit ELF"):
        section_contents(b"MZ" + bytes(62), COVFUN)


def test_a_library_without_the_section_stops_the_judgement() -> None:
    with pytest.raises(LookupError, match="no __llvm_covfun section"):
        section_contents(elf({b"__a": b"xyz"}), COVFUN)


def test_a_record_with_a_hash_is_never_a_dummy() -> None:
    assert not is_dummy(1, DUMMY)


def test_one_region_without_a_counter_is_a_dummy() -> None:
    assert is_dummy(0, DUMMY)


def test_a_mapping_of_two_files_is_not_a_dummy() -> None:
    assert not is_dummy(0, uleb(2, 0, 1, 0, 1, 0, 1, 1, 0, 9, 0))


def test_a_mapping_with_an_expression_is_not_a_dummy() -> None:
    assert not is_dummy(0, uleb(1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 9))


def test_the_first_record_of_a_name_is_kept() -> None:
    assert records(record("f", REAL) + record("f", OTHER_REAL)) == {
        name_ref("f"): REAL,
    }


def test_a_real_record_replaces_a_dummy_of_its_name() -> None:
    assert records(record("f", DUMMY, 0) + record("f", REAL)) == {
        name_ref("f"): REAL,
    }


def test_a_dummy_replaces_no_real_record() -> None:
    assert records(record("f", REAL) + record("f", DUMMY, 0)) == {
        name_ref("f"): REAL,
    }


def test_a_side_without_a_counter_is_folded() -> None:
    assert mapped_branches(uleb(1, 0, 0, 1, BRANCH, 1, 0, 2, 7, 0, 8)) == (
        MappedBranch(0, (2, 7), (2, 8), False, True),
    )


def test_a_branch_without_any_counter_is_left_out() -> None:
    assert not mapped_branches(uleb(1, 0, 0, 1, BRANCH, 0, 0, 2, 7, 0, 8))


def test_every_other_kind_of_region_is_read_past() -> None:
    assert mapped_branches(uleb(
        1, 0, 1, 5, 6, 5,
        5, 1, 1, 0, 5,
        4, 1, 1, 0, 5,
        2 << 3, 1, 1, 0, 5,
        5 << 3, 0, 2, 1, 1, 0, 5,
        6 << 3, 1, 5, 1, 0, 0, 1, 200, 0, 209,
    )) == (MappedBranch(0, (5, 200), (5, 209), False, False),)


def test_each_files_lines_count_from_its_own_start() -> None:
    assert mapped_branches(uleb(
        2, 0, 1, 0,
        1, BRANCH, 1, 1, 3, 1, 0, 2,
        1, BRANCH, 1, 1, 3, 1, 0, 2,
    )) == (
        MappedBranch(0, (3, 1), (3, 2), False, False),
        MappedBranch(1, (3, 1), (3, 2), False, False),
    )


def test_an_unknown_kind_of_region_stops_the_judgement() -> None:
    with pytest.raises(KeyError):
        mapped_branches(uleb(1, 0, 0, 1, 7 << 3, 1, 1, 0, 2))


def test_a_name_is_referred_to_by_the_low_half_of_its_md5() -> None:
    assert name_ref("") == 0x04B2008FD98C1DD4


def test_a_function_is_found_by_its_own_name() -> None:
    assert mapping_of(records(record("_Z1fv", REAL)), "_Z1fv", FILE) == REAL


def test_a_local_function_is_found_under_its_file_and_a_colon() -> None:
    assert mapping_of(
        records(record(f"{FILE}:_Z1fv", REAL)), "_Z1fv", FILE,
    ) == REAL


def test_a_local_function_is_found_under_its_file_and_a_semicolon() -> None:
    assert mapping_of(
        records(record(f"{FILE};_Z1fv", REAL)), "_Z1fv", FILE,
    ) == REAL


def test_a_function_the_library_does_not_map_stops_the_judgement() -> None:
    with pytest.raises(LookupError, match="maps no function named _Z1gv"):
        mapping_of(records(record("_Z1fv", REAL)), "_Z1gv", FILE)
