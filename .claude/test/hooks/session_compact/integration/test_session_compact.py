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


def test_a_compaction_brings_back_the_order_of_work_and_says_what_is_forgotten(
    compact: Callable[..., str],
) -> None:
    assert compact() == f"{rules.PRIORITY_RULES}\n\n{session_compact.FORGOTTEN}"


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
    assert told == f"{rules.WATCHED_RULES}\n\n{session_compact.FORGOTTEN}"


@pytest.mark.usefixtures("ci_runs", "deltahdl_runs")
def test_a_compaction_while_deltahdl_yml_runs_says_that_nothing_is_done(
    compact: Callable[..., str]
) -> None:
    told = compact().removeprefix(f"{rules.PRIORITY_RULES}\n\n")
    assert told == f"{rules.CI_RULES}\n\n{session_compact.FORGOTTEN}"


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


@pytest.mark.parametrize(
    ("source", "forgotten"),
    [("compact", True), ("clear", True), ("resume", False), ("startup", False)],
)
def test_what_was_shown_is_forgotten_once_the_context_is_emptied(
    compact: Callable[..., str], scratch: Path, source: str, forgotten: bool
) -> None:
    event = {"scratchpad_dir": str(scratch)}
    rules.first_time(event, "a")
    compact(source)
    assert rules.first_time(event, "a") is forgotten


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
    ["Autopilot is on (bylabel). Its loop, ", "check CronList for the continue reminder"],
)
def test_a_compaction_says_that_autopilot_is_on(
    compact: Callable[..., str], expected: str
) -> None:
    assert expected in compact()


@pytest.fixture(name="with_state")
def fixture_with_state(compact: Callable[..., str], scratch: Path) -> Callable[[str], str]:
    def run(text: str) -> str:
        (scratch / rules.PUSH_STATE).write_text(text)
        return compact()

    return run


@pytest.mark.usefixtures("autopilot_on")
def test_a_compaction_brings_back_the_state_of_the_pushes(with_state: Callable[[str], str]) -> None:
    assert with_state("In hand: #5").endswith("reads:\nIn hand: #5")


@pytest.mark.usefixtures("autopilot_on")
@pytest.mark.parametrize(("more", "cut"), [(0, False), (1, True)])
def test_a_state_is_cut_to_the_room_claude_code_leaves_it(
    with_state: Callable[[str], str], more: int, cut: bool
) -> None:
    room = rules.TEXT_LIMIT - 1 - len(with_state(""))
    told = with_state("x" * (room + more))
    said = told.endswith("Read on in it for what is missing here.]")
    assert (len(told), said) == (rules.TEXT_LIMIT - 1, cut)


@pytest.mark.usefixtures("autopilot_on")
def test_a_new_session_with_autopilot_on_is_reminded(compact: Callable[..., str]) -> None:
    assert compact("startup").startswith("Autopilot is on, so check CronList")


def test_a_new_session_with_autopilot_off_is_told_nothing(compact: Callable[..., str]) -> None:
    assert compact("startup") == ""


@pytest.fixture(name="summarized")
def fixture_summarized(run_hook: Callable[..., str]) -> Callable[..., str]:
    def run(summary: str, agent_id: str = "") -> str:
        event = {"hook_event_name": "PostCompact", "compact_summary": summary}
        try:
            return run_hook("session_compact.py", {**event, "agent_id": agent_id})
        except SystemExit as stop:
            return str(stop.code or "")

    return run


def test_a_finding_the_summary_leaves_without_an_issue_is_shown_alone(
    summarized: Callable[..., str]
) -> None:
    told = summarized("1. In hand: #5\n   - **Not filed yet**: a slice crashes\n2. Next: #6")
    asked = rules.FILE_NOW.format(where="The summary of the compaction")
    assert told == f"{asked}\n\n- **Not filed yet**: a slice crashes"


@pytest.mark.usefixtures("repository", "deltahdl_runs")
def test_a_finding_in_the_summary_is_shown_while_deltahdl_yml_runs(
    summarized: Callable[..., str]
) -> None:
    assert summarized("To file: a slice crashes").endswith("\n\nTo file: a slice crashes")


def test_a_summary_without_a_finding_left_over_says_nothing(
    summarized: Callable[..., str]
) -> None:
    assert summarized("1. In hand: #5\n2. Next: #6") == ""


def test_an_agents_summary_is_not_looked_through(summarized: Callable[..., str]) -> None:
    assert summarized("To file: a slice crashes", agent_id="a1") == ""
