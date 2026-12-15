import sys
from collections.abc import Callable
from typing import Any
from unittest.mock import patch

import pytest

import assert_coverage_of_each_tier
from assert_coverage_of_each_tier import Exports, main

from .exports import (
    A_CPP, LOAD, PURE, ROOT, export, file_entry, function, library, region,
)

REACHED_LOAD = function(
    "_ZN5delta4LoadEv", ["src/a.cpp"], [region((10, 20, 12, 2), 5)],
)


def test_query_prints_the_clang_query_commands(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(sys, "argv", ["prog", "query"])
    main()
    assert capsys.readouterr().out.startswith("set output diag\n")


def test_query_answers_zero(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "argv", ["prog", "query"])
    assert main() == 0


def test_an_unknown_tier_answers_two(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "argv", ["prog", "system", "/w", "m.txt", "l.so",
                                      "m.json"])
    assert main() == 2


def test_the_e2e_tier_given_a_clang_query_output_answers_two(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(sys, "argv",
                        ["prog", "e2e", "/w", "m.txt", "deltahdl", "m.json"])
    assert main() == 2


def test_a_missing_argument_answers_two(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "argv", ["prog", "unit", "/w", "m.txt", "l.so"])
    assert main() == 2


def test_an_e2e_tier_missing_an_argument_answers_two(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(sys, "argv", ["prog", "e2e", "/w", "deltahdl"])
    assert main() == 2


def _status_over(
    monkeypatch: pytest.MonkeyPatch, argv: list[str], report: dict[str, Any],
) -> int:
    monkeypatch.setattr(sys, "argv", ["prog", *argv])
    with (
        patch.object(
            assert_coverage_of_each_tier, "read_bodies",
            return_value=frozenset({("src/a.cpp", 10, 20)}),
        ),
        patch.object(
            assert_coverage_of_each_tier, "read_records",
            return_value=library(LOAD, PURE),
        ),
        patch.object(
            assert_coverage_of_each_tier, "read_exports",
            return_value=Exports(report, report),
        ),
    ):
        return main()


def test_a_tier_whose_functions_are_reached_answers_zero(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    assert _status_over(
        monkeypatch, ["integration", ROOT, "m.txt", "l.so", "m.json"],
        export([file_entry("src/a.cpp", (3, 3), (0, 0))], [REACHED_LOAD]),
    ) == 0


def test_a_tier_with_a_gap_answers_one(monkeypatch: pytest.MonkeyPatch) -> None:
    assert _status_over(
        monkeypatch, ["e2e", ROOT, "deltahdl", "m.json"],
        export([A_CPP], [LOAD, PURE]),
    ) == 1


def test_running_the_package_exits_with_the_status_main_returned(
    exit_code_of_the_package: Callable[[Callable[[], object]], int | str | None],
) -> None:
    assert exit_code_of_the_package(lambda: 2) == 2
