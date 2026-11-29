import io
import json
import sys
from pathlib import Path
from typing import Any

import pytest

from assert_coverage_of_each_tier import main

from ..unit.exports import (
    A_CPP,
    LOAD,
    PURE,
    ROOT,
    elf_mapping,
    export,
    file_entry,
    function,
    region,
)

REACHED_LOAD = function(
    "_ZN5delta4LoadEv", ["src/a.cpp"], [region((10, 20, 12, 2), 5)],
)


def run(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, tier: str,
    report: dict[str, Any],
) -> int:
    matches = tmp_path / "matches.txt"
    matches.write_text(f'{ROOT}/src/a.cpp:10:20: note: "body" binds here\n')
    library = tmp_path / "libdeltahdl.so"
    library.write_bytes(elf_mapping(LOAD, PURE))
    monkeypatch.setattr(sys, "argv",
                        ["prog", tier, ROOT, str(matches), str(library)])
    monkeypatch.setattr(sys, "stdin", io.StringIO(json.dumps(report)))
    return main()


def test_a_tier_with_gaps_answers_one(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    assert run(monkeypatch, tmp_path, "integration", export([A_CPP], [LOAD, PURE])) == 1


def test_each_gap_is_printed(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    run(monkeypatch, tmp_path, "integration", export([A_CPP], [LOAD, PURE]))
    assert "::error file=src/a.cpp,line=11::line 11 of _ZN5delta4LoadEv" in (
        capsys.readouterr().out
    )


def test_a_tier_its_tests_reach_in_full_answers_zero(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    assert run(monkeypatch, tmp_path, "integration", export(
        [file_entry("src/a.cpp", (3, 3), (0, 0))], [REACHED_LOAD],
    )) == 0


def run_e2e(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, report: dict[str, Any],
) -> int:
    program = tmp_path / "deltahdl"
    program.write_bytes(elf_mapping(LOAD, PURE))
    monkeypatch.setattr(sys, "argv", ["prog", "e2e", ROOT, str(program)])
    monkeypatch.setattr(sys, "stdin", io.StringIO(json.dumps(report)))
    return main()


def test_the_e2e_tier_reports_a_line_no_e2e_test_reaches(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    run_e2e(monkeypatch, tmp_path, export([A_CPP], [LOAD, PURE]))
    assert "line 11 of _ZN5delta4LoadEv is reached by no e2e test" in (
        capsys.readouterr().out
    )


def test_the_e2e_tier_reports_a_branch_side_no_e2e_test_takes(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    run_e2e(monkeypatch, tmp_path, export([A_CPP], [LOAD, PURE]))
    assert ("the condition at 2:7 in _ZN12_GLOBAL__N_14PureEv is never false "
            "under the e2e tests") in capsys.readouterr().out


def test_an_e2e_tier_its_tests_reach_in_full_answers_zero(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    assert run_e2e(monkeypatch, tmp_path, export(
        [file_entry("src/a.cpp", (3, 3), (0, 0))], [REACHED_LOAD],
    )) == 0
