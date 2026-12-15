from assert_subclause_citations import citations_by_file


def test_a_citing_cpp_file_is_keyed_by_its_path() -> None:
    assert citations_by_file({"sub/a.cpp": 'Subclause("11.4.14")'}) == {
        "sub/a.cpp": {"11.4.14"},
    }


def test_a_citing_header_is_keyed_by_its_path() -> None:
    assert citations_by_file({"sub/b.h": 'Subclause("A.10")'}) == {
        "sub/b.h": {"A.10"},
    }


def test_a_source_citing_nothing_is_left_out() -> None:
    assert not citations_by_file({"quiet.cpp": "int main() { return 0; }"})
