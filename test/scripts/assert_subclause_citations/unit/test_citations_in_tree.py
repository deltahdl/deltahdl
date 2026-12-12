import re
from collections.abc import Callable, Mapping
from pathlib import Path

import pytest

from assert_subclause_citations import citations_in_tree

TreeBuilder = Callable[[Mapping[str, str]], Path]


def test_a_citing_cpp_file_is_keyed_by_its_path(
    make_tree: TreeBuilder,
) -> None:
    root = make_tree({"a.cpp": 'Subclause("11.4.14")'})
    assert citations_in_tree(root) == {str(root / "a.cpp"): {"11.4.14"}}


def test_a_citing_header_is_keyed_by_its_path(
    make_tree: TreeBuilder,
) -> None:
    root = make_tree({"b.h": 'Subclause("A.10")'})
    assert citations_in_tree(root) == {str(root / "b.h"): {"A.10"}}


def test_a_citing_source_in_a_subdirectory_is_found(
    make_tree: TreeBuilder,
) -> None:
    root = make_tree({"sub/deep.cpp": 'Subclause("1.5")'})
    found = citations_in_tree(root)
    assert found == {str(root / "sub" / "deep.cpp"): {"1.5"}}


def test_a_file_that_is_neither_cpp_nor_h_is_not_read(
    make_tree: TreeBuilder,
) -> None:
    root = make_tree({"notes.txt": 'Subclause("11.4.14")'})
    assert not citations_in_tree(root)


def test_a_source_citing_nothing_is_left_out(
    make_tree: TreeBuilder,
) -> None:
    root = make_tree({"quiet.cpp": "int main() { return 0; }"})
    assert not citations_in_tree(root)


def test_a_root_that_does_not_exist_is_named_in_a_raise(tmp_path: Path) -> None:
    absent = tmp_path / "absent"
    with pytest.raises(
        NotADirectoryError, match=f"^{re.escape(str(absent))} is not a directory$",
    ):
        citations_in_tree(absent)


def test_a_root_that_is_a_file_is_named_in_a_raise(tmp_path: Path) -> None:
    source = tmp_path / "a.cpp"
    source.write_text('Subclause("11.4.14")')
    with pytest.raises(
        NotADirectoryError, match=f"^{re.escape(str(source))} is not a directory$",
    ):
        citations_in_tree(source)
