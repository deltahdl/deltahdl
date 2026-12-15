import re
from collections.abc import Callable, Mapping
from pathlib import Path

import pytest

from assert_subclause_citations import (
    citations_by_file, cpp_sources, main, messages_citing_two_subclauses,
)

TreeBuilder = Callable[[Mapping[str, str]], Path]


def test_a_source_is_keyed_by_its_path(make_tree: TreeBuilder) -> None:
    root = make_tree({"a.cpp": "int a;\n"})
    assert cpp_sources(root) == {str(root / "a.cpp"): "int a;\n"}


def test_a_citing_source_in_a_subdirectory_is_found(
    make_tree: TreeBuilder,
) -> None:
    root = make_tree({"sub/deep.cpp": 'Subclause("1.5")'})
    assert citations_by_file(cpp_sources(root)) == {
        str(root / "sub" / "deep.cpp"): {"1.5"},
    }


def test_a_file_that_is_neither_cpp_nor_h_is_not_read(
    make_tree: TreeBuilder,
) -> None:
    root = make_tree({"notes.txt": 'Subclause("11.4.14")'})
    assert not citations_by_file(cpp_sources(root))


def test_a_file_that_is_not_c_plus_plus_is_not_read(
    make_tree: TreeBuilder,
) -> None:
    root = make_tree({
        "one.cpp": 'diag.Error(loc, "shared", Subclause("6.21"));',
        "notes.txt": 'diag.Error(loc, "shared", Subclause("13.3.2"));',
    })
    assert not messages_citing_two_subclauses(cpp_sources(root))


def test_a_header_is_read_as_a_source_is(make_tree: TreeBuilder) -> None:
    both = 'diag.Warning(loc, "in a header", Subclause("{}"));'
    root = make_tree({
        "sub/a.h": both.format("30.4.1"),
        "sub/b.h": both.format("31.2"),
    })
    assert messages_citing_two_subclauses(cpp_sources(root))["in a header"] == {
        "30.4.1", "31.2",
    }


def test_a_root_that_does_not_exist_is_named_in_a_raise(tmp_path: Path) -> None:
    absent = tmp_path / "absent"
    with pytest.raises(
        NotADirectoryError, match=f"^{re.escape(str(absent))} is not a directory$",
    ):
        main(absent)


def test_a_root_that_is_a_file_is_named_in_a_raise(tmp_path: Path) -> None:
    source = tmp_path / "a.cpp"
    source.write_text('Subclause("11.4.14")')
    with pytest.raises(
        NotADirectoryError, match=f"^{re.escape(str(source))} is not a directory$",
    ):
        main(source)
