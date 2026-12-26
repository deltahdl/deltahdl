from collections.abc import Callable
from types import SimpleNamespace
from typing import Any

import pytest

GATE = "assert-coverage-unit-tests"
NAME = "src/na\u00efve.cpp"


@pytest.mark.usefixtures("pushed")
def test_a_gap_in_a_file_whose_name_git_quotes_is_charged_to_the_push_that_added_it(
    start: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    push: Callable[[dict[str, str]], str],
    job: Callable[..., dict[str, Any]],
    ci_run: Callable[..., dict[str, Any]],
) -> None:
    gap = f"##[error]line 2 of Spare() is reached by no unit test [{NAME}]"
    github([[ci_run(conclusion="failure")]], {7: [job(GATE, "failure", 3)]}, {3: [gap]})
    result = start("judge_run.py", push({NAME: "int Spare() {\n  return 1;\n}\n"}))
    assert [line.split(":")[0] for line in result.out if line.startswith("COVERAGE GAP")] == [
        "COVERAGE GAP ON A LINE THIS PUSH ADDED"
    ]
