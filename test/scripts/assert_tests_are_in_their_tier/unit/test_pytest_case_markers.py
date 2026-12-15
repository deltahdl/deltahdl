from collections.abc import Callable, Generator
from typing import Any
from unittest.mock import MagicMock, call, patch

import pytest

from assert_tests_are_in_their_tier import pytest_case_markers, read_trace
from assert_tests_are_in_their_tier.pytest_case_markers import (
    case_name, pytest_runtest_call,
)

from .strace_lines import case_lines

NODE = "unit/test_a.py::test_b[x]"


def _marks_around(
    end: Callable[[Generator[None, object, object]], object],
) -> list[Any]:
    with patch.object(pytest_case_markers, "write_case_marker") as write:
        hook = pytest_runtest_call(MagicMock(nodeid=NODE))
        next(hook)
        end(hook)
        return list(write.call_args_list)


def _return(hook: Generator[None, object, object]) -> None:
    with pytest.raises(StopIteration):
        hook.send(None)


def _raise(hook: Generator[None, object, object]) -> None:
    with pytest.raises(AssertionError):
        hook.throw(AssertionError())


def test_a_case_is_marked_before_its_call() -> None:
    assert _marks_around(lambda _: None) == [call("start", NODE)]


@pytest.mark.parametrize("end", [_return, _raise])
def test_a_case_is_marked_after_its_call_however_it_ends(
    end: Callable[[Generator[None, object, object]], object],
) -> None:
    assert _marks_around(end) == [call("start", NODE), call("end", NODE)]


@pytest.mark.parametrize(("nodeid", "name"), [
    (NODE, NODE),
    ('t.py::t["a"]', "t.py::t[%22a%22]"),
    ("t.py::t[a\\nb]", "t.py::t[a%5cnb]"),
    ("t.py::t[a\nb]", "t.py::t[a%0ab]"),
    ("t.py::t[§5]", "t.py::t[%a75]"),
])
def test_a_character_that_would_cut_the_marker_short_is_written_as_its_code(
    nodeid: str, name: str,
) -> None:
    assert case_name(nodeid) == name


def test_a_written_name_is_read_back_whole() -> None:
    name = case_name('t.py::t["a\\b"]')
    assert read_trace(case_lines(name)).cases == (name,)
