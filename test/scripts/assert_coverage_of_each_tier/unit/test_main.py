import runpy
import sys

import pytest

from assert_coverage_of_each_tier import main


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


def test_running_the_package_exits_with_the_status_main_returned(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(sys, "argv", ["prog"])
    with pytest.raises(SystemExit, match="^2$"):
        runpy.run_module("assert_coverage_of_each_tier", run_name="__main__")
