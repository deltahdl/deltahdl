import subprocess
import sys
from pathlib import Path

import pytest

JUDGE = Path(__file__).resolve().parents[4] / "scripts/judge_run.py"
TESTS = "run-unit-tests-for-coverage"


@pytest.mark.parametrize(("name", "ending", "code", "verdict"), [
    (TESTS, "success", 0, "VERDICT: CLEAN (runs 7)"), (TESTS, "failure", 1, "VERDICT: RED (runs 7)"),
    (TESTS, "neutral", 4, "VERDICT: TESTS DID NOT PASS (runs 7)"),
    (TESTS, "cancelled", 3, "VERDICT: SUPERSEDED (runs 7): a newer push cancelled 1 job(s); judge that push's runs."),
])
def test_the_command_run_after_a_push_gives_its_verdict(github, repository, pushed, job, ci_run, name, ending, code, verdict):
    github([[ci_run(conclusion=ending)]], {7: [job(name, ending, 3)]}, {3: ["##[error]bad"]})
    done = subprocess.run(["bash", "-c", f'"{sys.executable}" "{JUDGE}" "$(git rev-parse HEAD)"'], cwd=repository, capture_output=True, text=True, check=False)
    assert (done.returncode, [line for line in done.stdout.splitlines() if line.startswith("VERDICT")]) == (code, [verdict])


def test_an_answer_from_github_that_cannot_be_read_gives_no_verdict(start, github, program, pushed):
    github()
    program("gh", "print('owner/deltahdl' if sys.argv[1] == 'repo' else '')")
    result = start("judge_run.py", pushed)
    assert (result.code, "VERDICT" in "\n".join(result.out), "printed what is not JSON" in result.err) == (1, False, True)
