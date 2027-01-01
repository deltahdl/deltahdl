import argparse
from pathlib import Path
from typing import Any

import pytest

import autopilot


def options(**given: Any) -> argparse.Namespace:
    return argparse.Namespace(
        **{"issue": None, "floor": None, "label": None, "skip_label": [], "no_loop": False, **given}
    )


@pytest.mark.parametrize(("form", "given", "expected"), [
    ("bysubclause", {}, "lowest subclause"),
    ("byclause", {}, "lowest numbered clause"),
    ("byissuefloor", {"floor": 7}, "open issues above #7"),
    ("bylabel", {"label": "memories"}, "labelled 'memories'"),
    ("bynolabel", {}, "An issue that carries any label is not this loop's work"),
    ("byissue", {"issue": 7}, "Work issue #7"),
    ("bylabel", {"label": "a", "skip_label": ["b"]}, "An issue labelled 'b' is left to a person"),
    ("bylabel", {"label": "a", "no_loop": True}, "Autopilot has dropped its loop"),
])
def test_the_loop_says_which_issues_it_works(
    form: str, given: dict[str, Any], expected: str
) -> None:
    assert expected in autopilot.loop_text(form, options(**given))


@pytest.mark.parametrize("form", sorted(autopilot.DESCRIPTIONS))
def test_every_form_sizes_its_groups_by_tracing(form: str) -> None:
    given = options(issue=7, floor=7, label="memories")
    assert autopilot.GROUPING in autopilot.loop_text(form, given)


@pytest.mark.parametrize("label", ["a", "assert-coverage-unit-tests"])
def test_a_push_of_the_loop_finishes_its_task_whatever_its_label(label: str) -> None:
    told = autopilot.loop_text("bylabel", options(label=label))
    assert "One push finishes one task, with every issue it names and every problem found" in told


@pytest.mark.parametrize(("state", "expected"), [
    ({"skip_labels": ["later", "never"]}, {"later", "never"}),
    ({}, set()),
    (None, set()),
])
def test_the_skipped_labels_are_read_from_the_session_of_the_event(
    tmp_path: Path, state: autopilot.State | None, expected: set[str]
) -> None:
    if state is not None:
        autopilot.save(tmp_path, state)
    assert autopilot.skipped_in({"scratchpad_dir": str(tmp_path)}) == expected


def test_an_event_without_a_scratchpad_skips_no_label() -> None:
    assert autopilot.skipped_in({}) == frozenset()


def test_one_named_issue_has_no_loop_to_drop() -> None:
    assert "dropped its loop" not in autopilot.loop_text("byissue", options(issue=7, no_loop=True))


@pytest.mark.parametrize(("form", "given", "expected"), [
    ("bysubclause", {}, "number,title"),
    ("bysubclause", {"skip_label": ["a"]}, "number,title,labels"),
    ("byclause", {}, "number,title,labels"),
])
def test_the_list_command_asks_for_the_fields_it_reads(
    form: str, given: dict[str, Any], expected: str
) -> None:
    command = autopilot.list_command(form, options(**given))
    assert command[command.index("--json") + 1] == expected


def test_the_list_command_asks_for_every_open_issue() -> None:
    assert autopilot.list_command("byclause", options())[:8] == [
        "issue", "list", "--state", "open", "--limit", "10000", "--json", "number,title,labels"]


def test_the_list_command_for_a_label_asks_for_that_label() -> None:
    assert autopilot.list_command("bylabel", options(label="memories"))[2:4] == [
        "--label",
        "memories",
    ]


def test_the_list_command_leaves_out_a_skipped_label() -> None:
    command = autopilot.list_command("bylabel", options(label="a", skip_label=["needs decision"]))
    assert command[-1].startswith('map(select(all(.labels[]; .name != "needs decision"))) | ')
