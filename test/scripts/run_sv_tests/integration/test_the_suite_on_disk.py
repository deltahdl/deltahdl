import os
import sys
from pathlib import Path
from types import ModuleType
from unittest.mock import patch
from xml.etree import ElementTree

import pytest

from ..command_line import command_line


def _write_suite_libraries(
    tmp_path: Path, libs_json: str, checked_out: tuple[str, ...] = (),
) -> Path:
    conf = tmp_path / "conf" / "runners"
    conf.mkdir(parents=True)
    (conf / "libs.json").write_text(libs_json)
    for rel in checked_out:
        path = tmp_path / "third_party" / rel
        if rel.endswith(".sv"):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("package uvm_pkg; endpackage\n")
        else:
            path.mkdir(parents=True, exist_ok=True)
    return tmp_path / "tests"


_UVM_LIBS_JSON = (
    '{"uvm": {"files": ["tests/uvm/src/uvm_pkg.sv"],'
    ' "incdirs": ["tests/uvm/src"]}}'
)


def test_load_libraries_resolves_paths_against_the_suite_third_party(
    rst: ModuleType, tmp_path: Path,
) -> None:
    test_dir = _write_suite_libraries(
        tmp_path, _UVM_LIBS_JSON,
        ("tests/uvm/src/uvm_pkg.sv", "tests/uvm/src"),
    )
    with patch.object(rst, "TEST_DIR", test_dir):
        libraries = rst.load_libraries()
    third_party = tmp_path / "third_party" / "tests" / "uvm" / "src"
    assert libraries == {
        "uvm": rst.Library(
            (str(third_party / "uvm_pkg.sv"),), (str(third_party),),
            ("UVM_NO_DPI",),
        ),
    }


def test_load_libraries_gives_a_library_it_knows_no_define_for_none(
    rst: ModuleType, tmp_path: Path,
) -> None:
    test_dir = _write_suite_libraries(
        tmp_path,
        '{"other": {"files": ["tests/other/pkg.sv"], "incdirs": []}}',
        ("tests/other/pkg.sv",),
    )
    with patch.object(rst, "TEST_DIR", test_dir):
        libraries = rst.load_libraries()
    assert libraries["other"].defines == ()


def test_load_libraries_raises_naming_a_library_not_checked_out(
    rst: ModuleType, tmp_path: Path,
) -> None:
    test_dir = _write_suite_libraries(
        tmp_path, _UVM_LIBS_JSON, ("tests/uvm/src",),
    )
    with (
        patch.object(rst, "TEST_DIR", test_dir),
        pytest.raises(FileNotFoundError, match="library 'uvm' names .*uvm_pkg.sv"),
    ):
        rst.load_libraries()


def test_load_libraries_raises_when_the_suite_has_no_libs_json(
    rst: ModuleType, tmp_path: Path,
) -> None:
    with (
        patch.object(rst, "TEST_DIR", tmp_path / "tests"),
        pytest.raises(FileNotFoundError),
    ):
        rst.load_libraries()


def _suite_holding(tmp_path: Path, *files: str) -> Path:
    for name in files:
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("module m; endmodule\n")
    return tmp_path


def _collected(rst: ModuleType, suite: Path, chapter: str | None) -> list[str]:
    with patch.object(rst, "TEST_DIR", suite):
        found: list[str] = rst.collect_tests(chapter)
    return [str(Path(path).relative_to(suite)) for path in found]


def test_collects_the_sources_of_every_chapter_at_any_depth(
    rst: ModuleType, tmp_path: Path,
) -> None:
    suite = _suite_holding(
        tmp_path, "chapter-10/a.sv", "chapter-5/deep/er/b.sv",
        "chapter-5/notes.txt", "generic/c.sv",
    )
    assert _collected(rst, suite, None) == [
        "chapter-5/deep/er/b.sv", "chapter-10/a.sv",
    ]


def test_collects_the_sources_of_the_chapter_asked_for_alone(
    rst: ModuleType, tmp_path: Path,
) -> None:
    suite = _suite_holding(
        tmp_path, "chapter-5/a.sv", "chapter-55/b.sv", "chapter-6/c.sv",
    )
    assert _collected(rst, suite, "5") == ["chapter-5/a.sv"]


def _printed_after_the_pipe_broke(rst: ModuleType, tmp_path: Path) -> str:
    path = tmp_path / "stdout.txt"
    with (
        path.open("w", encoding="utf-8") as stdout,
        command_line(),
        patch.object(sys, "stdout", stdout),
        patch.object(rst, "check_binary"),
        patch.object(rst, "collect_tests", return_value=["/x/a.sv"]),
        patch.object(rst, "load_libraries", return_value={}),
        patch.object(rst, "suite_revision", return_value="c0ffee"),
        patch.object(rst, "_run_all", side_effect=BrokenPipeError),
    ):
        with pytest.raises(SystemExit, match="^1$"):
            rst.main()
        print("after the pipe broke", file=stdout, flush=True)
    return path.read_text(encoding="utf-8")


def test_standard_output_goes_nowhere_once_its_pipe_broke(
    rst: ModuleType, tmp_path: Path,
) -> None:
    assert _printed_after_the_pipe_broke(rst, tmp_path) == ""


def test_a_file_runs_on_each_processor_of_the_machine_but_one(
    rst: ModuleType,
) -> None:
    assert rst.worker_count() == max(1, (os.cpu_count() or 1) - 1)


def test_the_report_keeps_a_character_outside_ascii(
    rst: ModuleType, tmp_path: Path,
) -> None:
    result = {
        "name": "a.sv", "chapter": "chapter-5", "status": "fail", "time": 0.1,
        "stderr": "§5.10",
    }
    rst.write_junit_xml([result], 1.0, str(tmp_path / "report.xml"))
    report = ElementTree.parse(tmp_path / "report.xml")
    assert report.findtext(".//failure") == "§5.10"
