from collections.abc import Callable, Mapping
from pathlib import Path
from unittest.mock import patch

import pytest

import assert_subclause_citations


def _status_over(sources: Mapping[str, str]) -> int:
    with (
        patch.object(assert_subclause_citations, "cpp_sources", return_value=sources),
        patch.object(
            assert_subclause_citations, "known_subclauses",
            return_value={"11.4.14", "A.10"},
        ),
    ):
        return assert_subclause_citations.main(Path("tree"))


def test_a_tree_citing_only_real_clauses_answers_zero() -> None:
    assert _status_over({"good.cpp": 'Subclause("11.4.14")'}) == 0


def test_a_tree_citing_a_number_with_no_clause_answers_one() -> None:
    assert _status_over({"bad.cpp": 'Subclause("6.20.3.1")'}) == 1


def test_the_report_names_the_file_the_bad_citation_is_in(
    capsys: pytest.CaptureFixture[str],
) -> None:
    _status_over({"tree/bad.cpp": 'Subclause("6.20.3.1")'})
    assert "::error file=tree/bad.cpp::" in capsys.readouterr().out


def test_the_report_names_the_citation_that_has_no_clause(
    capsys: pytest.CaptureFixture[str],
) -> None:
    _status_over({"nowhere.cpp": 'Subclause("6.20.3.1")'})
    assert "cites 6.20.3.1" in capsys.readouterr().out


SHARED = {
    "one.cpp": 'diag.Error(loc, "shared", Subclause("11.4.14"));',
    "two.cpp": 'diag.Error(loc, "shared", Subclause("A.10"));',
}


def test_a_tree_reporting_one_message_under_two_clauses_answers_one() -> None:
    assert _status_over(SHARED) == 1


def test_the_report_quotes_the_message_and_names_both_clauses(
    capsys: pytest.CaptureFixture[str],
) -> None:
    _status_over(SHARED)
    assert '"shared" is reported under §11.4.14, §A.10' in capsys.readouterr().out


def test_running_the_package_exits_with_the_status_main_returned(
    exit_code_of_the_package: Callable[[Callable[[], object]], int | str | None],
) -> None:
    assert exit_code_of_the_package(lambda: 1) == 1
