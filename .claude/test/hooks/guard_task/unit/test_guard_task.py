import guard_task


def test_tasks_are_named_by_their_numbers():
    assert guard_task.describe(["1", "2"]) == "#1, #2"
