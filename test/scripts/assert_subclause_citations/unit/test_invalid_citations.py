from assert_subclause_citations import invalid_citations

KNOWN = {"11.4.14", "A.10"}


def test_a_citation_the_clause_list_lacks_is_reported() -> None:
    reported = invalid_citations({"bad.cpp": 'Subclause("6.20.3.1")'}, KNOWN)
    assert reported == {"bad.cpp": {"6.20.3.1"}}


def test_a_citation_the_clause_list_holds_is_not_reported() -> None:
    assert not invalid_citations({"good.cpp": 'Subclause("11.4.14")'}, KNOWN)


def test_only_the_file_holding_the_bad_citation_is_named() -> None:
    sources = {
        "good.cpp": 'Subclause("A.10")',
        "bad.cpp": 'Subclause("6.20.3.1")',
    }
    assert set(invalid_citations(sources, KNOWN)) == {"bad.cpp"}
