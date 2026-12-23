from collections.abc import Callable
from types import SimpleNamespace
from typing import Any

DEFINITIONS = "assert-cpp-definition-is-used-in-src-report"


def test_each_finding_of_the_definition_job_is_named_as_stopping_the_next_push(
    start: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    pushed: str,
    job: Callable[..., dict[str, Any]],
    ci_run: Callable[..., dict[str, Any]],
) -> None:
    logs = {3: [
        "  Dead: src/a.h:3:5: type alias p_t is reached from no root",
        "  Dead: src/a.h:9:2: data member S::m is reached from no root",
        "##[error]Process completed with exit code 1.",
    ]}
    github([[ci_run(conclusion="failure")]], {7: [job(DEFINITIONS, "failure", 3)]}, logs)
    result = start("judge_run.py", pushed)
    assert (result.code, result.out[-2:]) == (1, ["  S::m", "  p_t"])
