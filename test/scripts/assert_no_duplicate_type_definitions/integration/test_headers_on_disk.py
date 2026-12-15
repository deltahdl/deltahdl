import re
from collections.abc import Callable
from pathlib import Path
from types import ModuleType

import pytest


def test_a_header_is_yielded_with_its_text(
    andt: ModuleType, header_tree: Callable[..., Path],
) -> None:
    root = header_tree(**{"a.h": "class F {\n};\n"})
    assert list(andt.headers([root])) == [(root / "a.h", "class F {\n};\n")]


def test_a_definition_in_a_cpp_file_is_not_read(
    andt: ModuleType, header_tree: Callable[..., Path],
) -> None:
    root = header_tree(
        **{"a.h": "class F {\n};\n", "b.cpp": "class F {\n};\n"},
    )
    assert andt.duplicate_definitions(andt.headers([root])) == {}


def test_headers_are_found_below_a_subdirectory(
    andt: ModuleType, header_tree: Callable[..., Path],
) -> None:
    root = header_tree(
        **{
            "one__a.h": "class F {\n};\n",
            "two__deep__b.h": "class F {\n};\n",
        },
    )
    assert len(andt.duplicate_definitions(andt.headers([root]))[("", "F")]) == 2


def test_a_root_that_does_not_exist_is_named_in_a_raise(
    andt: ModuleType, tmp_path: Path,
) -> None:
    absent = tmp_path / "absent"
    with pytest.raises(
        NotADirectoryError, match=f"^{re.escape(str(absent))} is not a directory$",
    ):
        andt.main([absent])


def test_a_root_that_does_not_exist_after_one_that_does_is_named_in_a_raise(
    andt: ModuleType, header_tree: Callable[..., Path], tmp_path: Path,
) -> None:
    absent = tmp_path / "absent"
    with pytest.raises(
        NotADirectoryError, match=f"^{re.escape(str(absent))} is not a directory$",
    ):
        andt.main([header_tree(**{"a.h": "class F {\n};\n"}), absent])


def test_a_root_that_is_a_file_is_named_in_a_raise(
    andt: ModuleType, tmp_path: Path,
) -> None:
    header = tmp_path / "a.h"
    header.write_text("class F {\n};\n")
    with pytest.raises(
        NotADirectoryError, match=f"^{re.escape(str(header))} is not a directory$",
    ):
        andt.main([header])
