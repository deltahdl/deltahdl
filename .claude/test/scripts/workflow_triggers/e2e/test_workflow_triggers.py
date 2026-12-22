from collections.abc import Callable
from types import SimpleNamespace
from typing import Any

import pytest

FORMS = "name: forms\non:\n  push:\n    branches:\n      - main\n    paths:\n      - {}\n"


@pytest.fixture(name="judged_with")
def fixture_judged_with(
    start: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    push: Callable[[dict[str, str]], str],
    ci_run: Callable[..., dict[str, Any]],
    job: Callable[..., dict[str, Any]],
) -> Callable[[str], SimpleNamespace]:
    def run(trigger: str) -> SimpleNamespace:
        push({"README.md": "A repository.\n", ".github/workflows/forms.yml": trigger})
        github([[ci_run(name="forms")]], {7: [job("a-job")]})
        return start("judge_run.py", push({"forms/a.txt": "A form.\n"}))

    return run


def test_a_push_is_judged_by_the_triggers_of_its_workflows(
    judged_with: Callable[[str], SimpleNamespace],
) -> None:
    result = judged_with(FORMS.format("forms/**"))
    assert (result.code, "VERDICT: CLEAN (runs 7)" in result.out) == (0, True)


def test_a_trigger_that_cannot_be_read_stops_the_judge(
    judged_with: Callable[[str], SimpleNamespace],
) -> None:
    result = judged_with(FORMS.format("'!forms/**'"))
    assert (result.code, "forms.yml at " in result.err, "hold !forms/**, a form" in result.err) == (
        1, True, True
    )
