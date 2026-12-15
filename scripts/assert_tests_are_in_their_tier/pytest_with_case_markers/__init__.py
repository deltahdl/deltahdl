import re
import sys
from collections.abc import Generator
from types import SimpleNamespace

import pytest

from lib.python.run_tests_common import write_case_marker

_ENDS_A_MARKER_EARLY = re.compile(r'["\\\x00-\x1f\x7f-\U0010ffff]')


def case_name(nodeid: str) -> str:
    return _ENDS_A_MARKER_EARLY.sub(lambda m: f"%{ord(m.group()):02x}", nodeid)


@pytest.hookimpl(wrapper=True, trylast=True)
def mark_call(item: pytest.Item) -> Generator[None, object, object]:
    name = case_name(item.nodeid)
    write_case_marker("start", name)
    try:
        return (yield)
    finally:
        write_case_marker("end", name)


def main() -> int:
    marker = SimpleNamespace(pytest_runtest_call=mark_call)
    return int(pytest.main(sys.argv[1:], plugins=[marker]))
