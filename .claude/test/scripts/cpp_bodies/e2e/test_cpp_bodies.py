from collections.abc import Callable
from types import SimpleNamespace
from typing import Any

import pytest

SOURCE = "int Edge(\n    int a) {\n  return a;\n}\n\nint Side(int a) {\n  return a;\n}\n"
GAP = "line {} of delta::Edge(int) is reached by no unit test"


@pytest.fixture(name="judged_edge")
def fixture_judged_edge(
    start: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    push: Callable[[dict[str, str]], str],
    job: Callable[..., dict[str, Any]],
    ci_run: Callable[..., dict[str, Any]],
) -> Callable[[int], list[str]]:
    def run(line: int) -> list[str]:
        github(
            [[ci_run(conclusion="failure")]],
            {7: [job("assert-coverage-unit-tests", "failure", 3)]},
            {3: [f"##[error]{GAP.format(line)}"]},
        )
        out: list[str] = start("judge_run.py", push({"src/edge.cpp": SOURCE})).out
        return out

    return run


@pytest.mark.usefixtures("pushed")
@pytest.mark.parametrize(("line", "charged"), [(3, True), (7, False)])
def test_a_gap_is_charged_to_a_push_only_in_the_function_it_names(
    judged_edge: Callable[[int], list[str]], line: int, charged: bool
) -> None:
    said = (
        "COVERAGE GAP ON A LINE THIS PUSH ADDED: assert-coverage-unit-tests:"
        f" {GAP.format(line)} [src/edge.cpp]"
    )
    assert (said in judged_edge(line)) is charged
