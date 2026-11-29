import io
import sys
from collections.abc import Callable

import pytest

from assert_tests_are_in_their_tier import main

Runner = Callable[[list[str], list[str]], int]


@pytest.fixture()
def run_main(monkeypatch: pytest.MonkeyPatch) -> Runner:
    def _run(argv: list[str], lines: list[str]) -> int:
        monkeypatch.setattr(sys, "argv", ["prog", *argv])
        monkeypatch.setattr(sys, "stdin", io.StringIO("".join(lines)))
        return main()
    return _run
