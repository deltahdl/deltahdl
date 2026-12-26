import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

JUDGE = Path(__file__).resolve().parents[4] / "scripts/judge_run.py"
TESTS = "run-unit-tests-for-coverage"


@pytest.fixture(name="typed")
def fixture_typed(
    github: Callable[..., None],
    repository: Path,
    job: Callable[..., dict[str, Any]],
    ci_run: Callable[..., dict[str, Any]],
) -> Callable[[str, str], tuple[int, list[str]]]:
    def run(name: str, ending: str) -> tuple[int, list[str]]:
        github([[ci_run(conclusion=ending)]], {7: [job(name, ending, 3)]}, {3: ["##[error]bad"]})
        done = subprocess.run(
            ["bash", "-c", f'"{sys.executable}" "{JUDGE}" "$(git rev-parse HEAD)"'],
            cwd=repository,
            capture_output=True,
            text=True,
            check=False,
        )
        return done.returncode, [
            line for line in done.stdout.splitlines() if line.startswith("VERDICT")
        ]

    return run


@pytest.mark.usefixtures("pushed")
@pytest.mark.parametrize(
    ("name", "ending", "code", "verdict"),
    [
        (TESTS, "success", 0, "VERDICT: CLEAN (runs 7)"),
        (TESTS, "failure", 1, "VERDICT: RED (runs 7)"),
        (TESTS, "neutral", 4, "VERDICT: TESTS DID NOT PASS (runs 7)"),
        (
            TESTS,
            "cancelled",
            6,
            (
                "VERDICT: CANCELLED (runs 7): Run 7 of deltahdl was cancelled and no newer push"
                " started it again (GitHub notes nothing)."
            ),
        ),
    ],
)
def test_the_command_run_after_a_push_gives_its_verdict(
    typed: Callable[[str, str], tuple[int, list[str]]],
    name: str,
    ending: str,
    code: int,
    verdict: str,
) -> None:
    assert typed(name, ending) == (code, [verdict])


def test_an_answer_from_github_that_cannot_be_read_gives_no_verdict(
    start: Callable[..., SimpleNamespace],
    github: Callable[..., None],
    program: Callable[[str, str], Path],
    pushed: str,
) -> None:
    github()
    program("gh", "print('owner/deltahdl' if sys.argv[1] == 'repo' else '')")
    result = start("judge_run.py", pushed)
    assert (
        (result.code, "VERDICT" in "\n".join(result.out), "printed what is not JSON" in result.err)
        == (1, False, True)
    )


@pytest.fixture(name="gap_everywhere")
def fixture_gap_everywhere(
    github: Callable[..., None],
    job: Callable[..., dict[str, Any]],
    ci_run: Callable[..., dict[str, Any]],
) -> str:
    gap = "line 8 of delta::Box::Area() const is reached by no unit test [src/box.cpp]"
    github(
        [[ci_run(conclusion="failure")]],
        {7: [job("assert-coverage-unit-tests", "failure", 3)]},
        {3: [f"##[error]{gap}"]},
    )
    return gap


def test_a_gap_charged_by_one_run_of_the_program_is_held_by_the_next(
    start: Callable[..., SimpleNamespace],
    gap_everywhere: str,
    push: Callable[[dict[str, str]], str],
    pushed: str,
) -> None:
    start("judge_run.py", pushed)
    result = start("judge_run.py", push({"src/other.cpp": "int Other();\n"}))
    assert (result.code, [line for line in result.out if gap_everywhere in line]) == (
        1,
        [
            (
                f"COVERAGE GAP STILL OPEN, FIRST CHARGED TO {pushed}: assert-coverage-unit-tests:"
                f" {gap_everywhere}"
            )
        ],
    )
