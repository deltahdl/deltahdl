from pathlib import Path

from assert_python_coverage_of_each_tier import (
    read_reports, read_sources, read_tests,
)


def test_every_python_source_below_the_package_is_read(tmp_path: Path) -> None:
    (tmp_path / "sub").mkdir()
    (tmp_path / "a.py").write_text("A = 1\n")
    (tmp_path / "sub" / "b.py").write_text("B = 2\n")
    (tmp_path / "clauses.txt").write_text("1.1\n")
    assert read_sources(str(tmp_path)) == {
        str(tmp_path / "a.py"): "A = 1\n",
        str(tmp_path / "sub" / "b.py"): "B = 2\n",
    }


def test_every_test_file_below_the_directory_is_listed(tmp_path: Path) -> None:
    (tmp_path / "unit").mkdir()
    (tmp_path / "unit" / "test_a.py").write_text("")
    (tmp_path / "unit" / "helpers.py").write_text("")
    (tmp_path / "test_loose.py").write_text("")
    assert read_tests(str(tmp_path)) == [
        str(tmp_path / "test_loose.py"), str(tmp_path / "unit" / "test_a.py"),
    ]


def test_each_report_is_read_under_the_tier_its_file_names(
    tmp_path: Path,
) -> None:
    (tmp_path / "unit.json").write_text('{"files": {}}')
    assert read_reports(str(tmp_path)) == {"unit": {"files": {}}}


def test_a_tier_without_a_report_file_has_no_report(tmp_path: Path) -> None:
    assert not read_reports(str(tmp_path))
