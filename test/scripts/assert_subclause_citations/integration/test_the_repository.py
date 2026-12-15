import runpy
from pathlib import Path

import pytest

from assert_subclause_citations import (
    cited_subclauses, cpp_sources, invalid_citations, known_subclauses,
    messages_citing_two_subclauses,
)


def test_the_committed_list_holds_a_clause_the_standard_defines() -> None:
    assert "11.4.14" in known_subclauses()


def test_the_committed_list_lacks_a_number_with_no_clause() -> None:
    assert "6.20.3.1" not in known_subclauses()


def test_the_diagnostic_header_cites_no_section_sign(repo_root: Path) -> None:
    header = repo_root / "src" / "common" / "diagnostic.h"
    assert "§11.4.14" not in cited_subclauses(header.read_text())


def test_every_citation_in_src_names_a_clause(repo_root: Path) -> None:
    assert not invalid_citations(cpp_sources(repo_root / "src"), known_subclauses())


def test_no_message_in_src_is_reported_under_two_subclauses(
    repo_root: Path,
) -> None:
    assert not messages_citing_two_subclauses(cpp_sources(repo_root / "src"))


def test_running_the_package_as_a_module_exits_zero(
    repo_root: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.chdir(repo_root)
    with pytest.raises(SystemExit, match="^0$"):
        runpy.run_module("assert_subclause_citations")
