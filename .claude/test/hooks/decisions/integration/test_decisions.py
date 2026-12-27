import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import citations
import decisions
import rules

BODY = """What is asked.

## What each related clause gives

- §6.18 says what such a type is and no more.
- §26.3 says how a name is imported, which settles nothing here.
"""
PUT_ON = "gh issue create --title T --label 'needs decision'"
ASKED = f"{PUT_ON} --body-file body.md"
pytestmark = pytest.mark.usefixtures("clauses")


@pytest.fixture(name="research")
def fixture_research(scratch: Path) -> Callable[..., None]:
    def write(need: str = "6.18 26.3", shown: str = "6.18 26.3", doc: str = "1800-2023") -> None:
        (scratch / decisions.RESEARCH).write_text(json.dumps({"doc": doc, "need": need.split()}))
        (scratch / citations.SESSION_LEDGER).write_text(
            "".join(f"{doc} {clause} 1 1\n" for clause in shown.split())
        )

    return write


@pytest.fixture(name="refusal")
def fixture_refusal(
    answer: Callable[..., dict[str, Any]], repository: Path, scratch: Path
) -> Callable[..., str]:
    def run(command: str, body: str | None = BODY) -> str:
        if body is not None:
            (repository / "body.md").write_text(body)
        event = {"scratchpad_dir": str(scratch), "tool_input": {"command": command}}
        return str(answer("guard_bash.py", event).get("permissionDecisionReason", ""))

    return run


@pytest.mark.parametrize(
    "command",
    [
        ASKED,
        "gh issue edit 5 --add-label='hooks,needs decision' -Fbody.md",
        f"{PUT_ON} -F - <<'EOF'\n{BODY}\nEOF",
        f"{PUT_ON} --body '{BODY}'",
        f'FILE=body.md; {PUT_ON} --body-file "$FILE"',
    ],
)
def test_the_label_goes_on_with_a_body_that_answers_for_every_clause(
    refusal: Callable[..., str], research: Callable[..., None], command: str
) -> None:
    research()
    assert refusal(command) == ""


def test_a_body_under_the_home_of_an_unknown_user_is_read_from_the_current_folder(
    refusal: Callable[..., str], research: Callable[..., None], repository: Path
) -> None:
    research()
    (repository / "~nosuchuser").mkdir()
    (repository / "~nosuchuser/x.md").write_text(BODY)
    assert refusal(f"{PUT_ON} --body-file ~nosuchuser/x.md") == ""


def test_a_question_about_uvm_is_answered_for_from_its_own_standard(
    refusal: Callable[..., str], research: Callable[..., None]
) -> None:
    research("5.3", "5.3", citations.UVM_DOC)
    body = f"{rules.RESEARCH_HEADING}\n\n- UVM §5.3 says nothing of such a call.\n"
    assert refusal(ASKED, body) == ""


@pytest.mark.parametrize(
    "command",
    [
        "gh issue create --title T --label hooks",
        "gh issue edit 5 --remove-label 'needs decision'",
        "gh issue list --label 'needs decision'",
        "gh api repos/a/b/issues --jq '.[] | select(.labels[].name == \"needs decision\")'",
        "echo 'needs decision' > note; echo",
        "echo 'this needs decision",
        "for label in a b; do gh issue edit 5 --add-label \"$label\"; done",
    ],
)
def test_a_command_that_puts_no_such_label_on_is_let_through(
    refusal: Callable[..., str], command: str
) -> None:
    assert refusal(command) == ""


def test_a_question_no_clause_bears_on_says_so_instead(refusal: Callable[..., str]) -> None:
    assert refusal(ASKED, "What is asked.\n\nNo clause: the fix loosens a hook.\n") == ""


def test_the_label_is_refused_while_no_research_is_recorded(refusal: Callable[..., str]) -> None:
    assert "and no research is recorded for it" in refusal(ASKED)


def test_the_label_is_refused_while_a_clause_is_unread(
    refusal: Callable[..., str], research: Callable[..., None]
) -> None:
    research(shown="6.18")
    assert "related listed, §26.3 has not been shown whole" in refusal(ASKED)


@pytest.mark.parametrize(
    ("body", "silent"),
    [
        ("- §6.18 says what such a type is, and §26.3 how a name goes.\n", "§6.18, §26.3"),
        (BODY.replace("- §26.3", "- It"), "§26.3"),
        ("## What each related clause gives\n\n§6.18, §26.3\n", "§6.18, §26.3"),
    ],
)
def test_the_label_is_refused_while_the_body_leaves_a_clause_unanswered(
    refusal: Callable[..., str], research: Callable[..., None], body: str, silent: str
) -> None:
    research()
    assert f"does not say what {silent} gives the question" in refusal(ASKED, body)


@pytest.mark.parametrize(
    "command",
    [
        PUT_ON,
        f'{PUT_ON} --body "$(cat body.md)"',
        f"{PUT_ON} --body-file other.md",
        f"{PUT_ON} --body-file - < body.md",
        f'{PUT_ON} --body-file "$FILE"',
        f"echo more >> body.md && {ASKED}",
    ],
)
def test_the_label_is_refused_with_a_body_the_hook_cannot_read(
    refusal: Callable[..., str], research: Callable[..., None], command: str
) -> None:
    research()
    assert "without a body the hook can read" in refusal(command)


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("gh api repos/a/b/issues/5/labels -f 'labels[]=needs decision'", "with gh api, where no"),
        (
            "for label in hooks 'needs decision'; do gh issue edit 5 --add-label \"$label\"; done",
            "names a label through a variable",
        ),
        (f"{PUT_ON} --body 'open", "a quote or a nested command the hook cannot read"),
    ],
)
def test_the_label_is_refused_where_the_hook_cannot_follow_it(
    refusal: Callable[..., str], command: str, expected: str
) -> None:
    assert expected in refusal(command)


@pytest.fixture(name="noted")
def fixture_noted(answer: Callable[..., dict[str, Any]], scratch: Path) -> Callable[..., str]:
    def run(command: str, output: str, **more: Any) -> str:
        event = {
            "scratchpad_dir": str(scratch),
            "tool_input": {"command": command},
            "tool_response": {"stdout": output},
            **more,
        }
        return str(answer("decisions.py", event, "hook-post").get("additionalContext", ""))

    return run


RELATED = "[lrm-related 1800-2023 from 6.18 need 6.18,26.3]\n"


@pytest.mark.parametrize(
    ("shown", "left"),
    [("6.18", "still to be shown whole: §26.3"), ("6.18 26.3", "all shown already")],
)
def test_the_research_is_recorded_with_what_is_left_of_it(
    noted: Callable[..., str], research: Callable[..., None], shown: str, left: str
) -> None:
    research(need="A", shown=shown)
    assert f"of its 2 clauses, {left}." in noted("lrm.py related", RELATED)


def test_the_last_research_is_the_one_that_counts(
    noted: Callable[..., str], scratch: Path
) -> None:
    for need in ("6.18,26.3", "11.4.14"):
        noted("lrm.py related", f"[lrm-related 1800-2023 from 6.18 need {need}]\n")
    assert decisions.needed({"scratchpad_dir": str(scratch)}) == {("1800-2023", "11.4.14")}


@pytest.mark.parametrize("more", [{"agent_id": "a1"}, {"scratchpad_dir": None}])
def test_research_is_recorded_for_the_session_alone(
    noted: Callable[..., str], more: dict[str, Any]
) -> None:
    assert noted("lrm.py related", RELATED, **more) == ""


@pytest.mark.parametrize("command", ["gh issue view 5", "gh issue list --state open"])
def test_meeting_a_labelled_issue_asks_for_its_research(
    noted: Callable[..., str], command: str
) -> None:
    assert rules.DECISION_RULES in noted(command, "labels:\tneeds decision\n")


@pytest.mark.parametrize(
    ("command", "output"),
    [
        ("gh issue view 5", "labels:\thooks\n"),
        ("gh issue view 5", "labels:\tneeds decision\n--\n## What each related clause gives\n"),
        ("cat notes", "labels:\tneeds decision\n"),
    ],
)
def test_nothing_is_asked_where_no_research_is_wanting(
    noted: Callable[..., str], command: str, output: str
) -> None:
    assert noted(command, output) == ""


def test_the_research_of_an_issue_is_asked_for_once(noted: Callable[..., str]) -> None:
    asked = [
        bool(noted(f"gh issue view {number}", "labels:\tneeds decision\n"))
        for number in (5, 5, 6)
    ]
    assert asked == [True, False, True]
