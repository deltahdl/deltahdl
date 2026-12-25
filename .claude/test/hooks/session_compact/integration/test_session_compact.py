import json
from collections.abc import Callable
from pathlib import Path

import pytest

import citations
import red_runs
import rules
import session_compact


@pytest.fixture(name="compact")
def fixture_compact(
    run_hook: Callable[..., str], scratch: Path, repository: Path
) -> Callable[..., str]:
    def run(source: str = "compact", agent_id: str = "") -> str:
        event = {"source": source, "scratchpad_dir": str(scratch), "cwd": str(repository)}
        return run_hook("session_compact.py", {**event, "agent_id": agent_id})

    return run


@pytest.fixture()
def autopilot_on(scratch: Path) -> None:
    (scratch / "autopilot.json").write_text(
        json.dumps({"form": "bylabel", "loop": "Work the list."})
    )


def test_a_compaction_brings_back_the_rules(compact: Callable[..., str]) -> None:
    assert compact().startswith(f"{rules.PRIORITY_RULES}\n\n{rules.LRM_RULES}")


@pytest.mark.parametrize(
    ("record", "opening"),
    [
        (
            '{"stops": [{"name": "Suite.Case", "said": "it failed", "charged": "a"}]}',
            f"{rules.RED_RULES} The failures: Suite.Case.\n\n",
        ),
        ("{", "{path}, where judge_run.py keeps what its last verdict listed, cannot be read"),
    ],
)
def test_a_compaction_opens_with_a_failed_run(
    compact: Callable[..., str], repository: Path, record: str, opening: str
) -> None:
    (repository / ".git/judge_run.json").write_text(record)
    path = str(red_runs.record_path(repository))
    assert compact().startswith(f"{rules.PRIORITY_RULES}\n\n{opening.replace('{path}', path)}")


@pytest.mark.usefixtures("ci_runs")
def test_a_compaction_while_a_run_is_watched_says_what_goes_on(
    compact: Callable[..., str], repository: Path
) -> None:
    stop = {"name": "Suite.Case", "said": "it failed", "charged": "a"}
    (repository / ".git/judge_run.json").write_text(json.dumps({"stops": [stop]}))
    told = compact().removeprefix(f"{rules.PRIORITY_RULES}\n\n")
    assert told.startswith(f"{rules.CI_RULES}\n\n{rules.LRM_RULES}")


@pytest.mark.parametrize(("label", "opens"), [("needs decision", False), ("later", True)])
def test_a_compaction_leaves_out_a_failure_that_waits_on_a_skipped_issue(
    compact: Callable[..., str], scratch: Path, repository: Path, label: str, opens: bool
) -> None:
    stop = {"name": "Area", "said": "a", "charged": "b", "waits": {"#5": ["needs decision"]}}
    (repository / ".git/judge_run.json").write_text(json.dumps({"stops": [stop]}))
    (scratch / "autopilot.json").write_text(
        json.dumps({"form": "bylabel", "loop": "Work the list.", "skip_labels": [label]})
    )
    assert (rules.RED_RULES in compact()) is opens


def test_a_compaction_forgets_what_was_shown(compact: Callable[..., str], scratch: Path) -> None:
    event = {"scratchpad_dir": str(scratch)}
    rules.first_time(event, "a")
    compact()
    assert rules.first_time(event, "a")


@pytest.mark.parametrize(
    ("agent_id", "left"), [("a1", {(citations.DEFAULT_DOC, "6.18")}), ("", set())]
)
@pytest.mark.parametrize("recorded", [citations.read_clauses, citations.declared])
def test_an_agents_compaction_leaves_the_sessions_clauses_alone(
    compact: Callable[..., str],
    declare: Callable[..., rules.Event],
    recorded: Callable[[rules.Event], set[citations.Clause]],
    agent_id: str,
    left: set[citations.Clause],
) -> None:
    event = declare("6.18")
    compact(agent_id=agent_id)
    assert recorded(event) == left


@pytest.mark.usefixtures("autopilot_on")
@pytest.mark.parametrize("source", ["compact", "startup"])
def test_an_agent_is_told_nothing(compact: Callable[..., str], source: str) -> None:
    assert compact(source, agent_id="a1") == ""


@pytest.mark.usefixtures("autopilot_on")
@pytest.mark.parametrize(
    "expected",
    ["Autopilot is on (bylabel). Work the list.", "check CronList for the continue reminder"],
)
def test_a_compaction_brings_back_autopilots_loop(
    compact: Callable[..., str], expected: str
) -> None:
    assert expected in compact()


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("In hand: #5", "reads:\nIn hand: #5\n"),
        (
            "x" * (session_compact.PUSH_STATE_LIMIT + 1),
            f"[Cut: these are the first {session_compact.PUSH_STATE_LIMIT} of its ",
        ),
    ],
)
def test_a_compaction_brings_back_the_state_of_the_pushes(
    compact: Callable[..., str], scratch: Path, text: str, expected: str
) -> None:
    (scratch / session_compact.PUSH_STATE).write_text(text)
    assert expected in compact()


def test_a_state_that_just_fits_is_not_cut(compact: Callable[..., str], scratch: Path) -> None:
    (scratch / session_compact.PUSH_STATE).write_text("x" * session_compact.PUSH_STATE_LIMIT)
    assert "[Cut:" not in compact()


@pytest.mark.usefixtures("autopilot_on")
def test_a_new_session_with_autopilot_on_is_reminded(compact: Callable[..., str]) -> None:
    assert compact("startup").startswith("Autopilot is on, so check CronList")


def test_a_new_session_with_autopilot_off_is_told_nothing(compact: Callable[..., str]) -> None:
    assert compact("startup") == ""
