from typing import Any

import pytest

import push_runs


@pytest.mark.parametrize(
    ("name", "status", "expected"),
    [
        ("builds", "queued", ["run 7 of builds"]),
        ("builds", "in_progress", ["run 7 of builds"]),
        ("builds", "completed", []),
        ("notes", "in_progress", []),
    ],
)
def test_only_an_unfinished_run_of_a_started_workflow_is_cancelled(
    name: str, status: str, expected: list[str]
) -> None:
    run: dict[str, Any] = {"databaseId": 7, "workflowName": name, "status": status}
    assert push_runs.cancelled([run], {"builds"}) == expected
