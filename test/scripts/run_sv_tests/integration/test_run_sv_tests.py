from collections.abc import Callable
from pathlib import Path
from types import ModuleType
from xml.etree import ElementTree as ET


def _junit_root_over_one_pass_and_one_failure(rst: ModuleType, tmp_path: Path) -> ET.Element:
    results = [
        {"name": "x.sv", "chapter": "chapter-5", "status": "pass",
         "time": 0.5, "stderr": ""},
        {"name": "y.sv", "chapter": "chapter-5", "status": "fail",
         "time": 0.3, "stderr": "lint error"},
    ]
    filepath = str(tmp_path / "results.xml")
    rst.write_junit_xml(results, 1.0, filepath)
    return ET.parse(filepath).getroot()


def test_write_junit_xml_names_the_suite(rst: ModuleType, tmp_path: Path) -> None:
    root = _junit_root_over_one_pass_and_one_failure(rst, tmp_path)
    assert (root.tag, root.attrib["name"]) == ("testsuite", "sv-tests")


def test_write_junit_xml_writes_a_testcase_for_each_result(rst: ModuleType, tmp_path: Path) -> None:
    root = _junit_root_over_one_pass_and_one_failure(rst, tmp_path)
    assert [tc.attrib["name"] for tc in root.findall("testcase")] == [
        "x.sv", "y.sv",
    ]


def test_write_junit_xml_carries_the_failure_text(rst: ModuleType, tmp_path: Path) -> None:
    root = _junit_root_over_one_pass_and_one_failure(rst, tmp_path)
    fail_tc = [
        tc for tc in root.findall("testcase") if tc.attrib["name"] == "y.sv"
    ][0]
    assert [f.text for f in fail_tc.findall("failure")] == ["lint error"]


def test_writes_junit_xml(
    rst: ModuleType,
    run_main_over_one_passing_file: Callable[[ModuleType, list[str]], None],
    tmp_path: Path,
    get_exit_code: Callable[[Callable[[], object]], int | str | None],
) -> None:
    xml_path = tmp_path / "report.xml"
    get_exit_code(
        lambda: run_main_over_one_passing_file(rst, ["--junit-xml", str(xml_path)]),
    )
    assert xml_path.exists()
