from pathlib import Path

import pytest

import citations
import guard_edit


@pytest.mark.parametrize(("name", "before", "after", "refused"), [
    ("src/a.cpp", "", 'Subclause("26.3")', True),
    ("src/a.cpp", 'Subclause("26.3")', 'Subclause("26.3") Subclause("26.3")', False),
    ("src/a.cpp", None, None, False),
    ("src/a.txt", "", 'Subclause("26.3")', False),
    ("scripts/a.cpp", "", 'Subclause("26.3")', False),
])
def test_only_a_citation_an_edit_adds_to_a_source_file_is_checked(
    monkeypatch: pytest.MonkeyPatch, name: str, before: str | None, after: str | None, refused: bool
) -> None:
    monkeypatch.setattr(citations, "known_clauses", dict)
    tool_input = {"old_string": before, "new_string": after}
    assert bool(guard_edit.new_citation_problems({}, name, Path(name), tool_input)) is refused
