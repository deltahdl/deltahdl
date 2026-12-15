from assert_subclause_citations import messages_citing_two_subclauses


def test_two_sites_sharing_a_message_are_reported_with_both_clauses() -> None:
    assert messages_citing_two_subclauses({
        "one.cpp": 'diag.Error(loc, "shared", Subclause("6.21"));',
        "two.cpp": 'diag.Error(loc, "shared", Subclause("13.3.2"));',
    }) == {"shared": {"6.21", "13.3.2"}}


def test_two_sites_agreeing_on_the_clause_are_not_reported() -> None:
    assert not messages_citing_two_subclauses({
        "one.cpp": 'diag.Error(loc, "shared", Subclause("6.21"));',
        "two.cpp": 'diag.Error(loc, "shared", Subclause("6.21"));',
    })


def test_two_messages_under_one_clause_are_not_reported() -> None:
    assert not messages_citing_two_subclauses({
        "one.cpp": ('diag.Error(loc, "first", Subclause("6.21"));'
                    'diag.Error(loc, "second", Subclause("6.21"));'),
    })
