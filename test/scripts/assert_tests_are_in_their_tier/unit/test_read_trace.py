from assert_tests_are_in_their_tier import OutsideCall, read_trace

from .strace_lines import OPEN_A_FILE, case_lines, outside


def test_a_start_marker_records_its_case() -> None:
    assert read_trace(case_lines("S.A")).cases == ("S.A",)


def test_a_run_line_gtest_prints_records_the_case_it_starts() -> None:
    assert read_trace(case_lines("S.A")).ran == ("S.A",)


def test_a_call_between_the_markers_is_charged_to_the_case() -> None:
    assert read_trace(case_lines("S.A", OPEN_A_FILE)).calls == (
        OutsideCall("S.A", "openat", 'AT_FDCWD, "data.txt", O_RDONLY) = 3'),
    )


def test_a_case_marked_inside_another_is_part_of_it() -> None:
    lines = case_lines("outer", *case_lines("inner"))
    assert read_trace(lines).cases == ("outer",)


def test_a_call_after_a_case_marked_inside_another_is_charged_to_the_outer(
) -> None:
    lines = case_lines("outer", *case_lines("inner"), OPEN_A_FILE)
    assert [call.case for call in read_trace(lines).calls] == ["outer"]


def test_a_call_before_the_first_case_starts_is_not_charged() -> None:
    assert not read_trace([OPEN_A_FILE, *case_lines("S.A")]).calls


def test_a_call_after_a_case_ends_is_not_charged() -> None:
    assert not read_trace([*case_lines("S.A"), OPEN_A_FILE]).calls


def test_a_write_to_standard_output_inside_a_case_is_not_charged() -> None:
    lines = case_lines("S.A", '100 write(1, "hello\\n", 6) = 6\n')
    assert not read_trace(lines).calls


def test_a_stat_of_an_open_descriptor_is_not_charged() -> None:
    stat = outside("newfstatat", '1, "", {st_mode=S_IFIFO}, AT_EMPTY_PATH')
    assert not read_trace(case_lines("S.A", stat)).calls


def test_a_stat_of_a_path_is_charged() -> None:
    stat = outside("statx", 'AT_FDCWD, "lib", AT_EMPTY_PATH, STATX_ALL, {}')
    assert len(read_trace(case_lines("S.A", stat)).calls) == 1


def test_a_line_that_resumes_a_call_is_skipped() -> None:
    lines = case_lines("S.A", "100 <... openat resumed>) = 3\n")
    assert not read_trace(lines).calls
