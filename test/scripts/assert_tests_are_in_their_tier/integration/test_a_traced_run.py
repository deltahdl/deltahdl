from collections.abc import Callable
from pathlib import Path

Runner = Callable[[list[str], list[str]], int]


def test_the_count_of_the_cases_pytest_ran_is_read_from_its_report(
    run_main: Runner, tmp_path: Path,
) -> None:
    report = tmp_path / "junit.xml"
    report.write_text('<testsuites><testcase name="a"/></testsuites>')
    marks = [
        f'100 write(-1, "deltahdl-case-{event} a\\n", 23) = -1 EBADF\n'
        for event in ("start", "end")
    ]
    assert run_main(["unit", "tests/unit", str(report)], marks) == 0
