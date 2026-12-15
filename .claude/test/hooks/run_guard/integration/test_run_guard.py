import json
import sys
from collections.abc import Callable
from pathlib import Path

import pytest

import run_guard

RULES = str(Path(run_guard.__file__).with_name("rules.py"))
EDIT = json.dumps({"tool_name": "Edit", "tool_input": {"file_path": RULES}})


@pytest.fixture(name="hook")
def fixture_hook(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Callable[..., str]:
    monkeypatch.setattr(sys, "stdin", sys.stdin)
    monkeypatch.setattr(sys, "argv", sys.argv)

    def run(text: str, event: str = "{}") -> str:
        path = tmp_path / "a_hook.py"
        path.write_text(text)
        return run_guard.run(path, ["one"], event)

    return run


@pytest.mark.parametrize(("text", "expected"), [
    ("import sys\nprint(sys.argv[1], sys.stdin.read())", "one {}\n"),
    ("import sys\nprint('a')\nsys.exit(0)", "a\n"),
    ("import sys\nprint('a')\nsys.exit()", "a\n"),
])
def test_a_hook_that_works_gives_its_own_answer(
    hook: Callable[..., str], text: str, expected: str
) -> None:
    assert hook(text) == expected


@pytest.mark.parametrize(("text", "expected"), [
    ("import sys\nprint('a')\nsys.exit(2)", "The a_hook.py hook failed (exit status 2)"),
    ("print('a')\nraise ValueError('bad')", "The a_hook.py hook failed (ValueError: bad)"),
    ("a = (", "The a_hook.py hook failed (SyntaxError: "),
])
def test_a_hook_that_fails_refuses_the_call(
    hook: Callable[..., str], text: str, expected: str
) -> None:
    answer = json.loads(hook(text))["hookSpecificOutput"]
    assert (
        (answer["permissionDecision"], answer["permissionDecisionReason"].startswith(expected))
        == ("deny", True)
    )


def test_a_hook_that_fails_still_lets_itself_be_repaired(hook: Callable[..., str]) -> None:
    assert (
        "permissionDecision" not in json.loads(hook("raise ValueError", EDIT))["hookSpecificOutput"]
    )


def test_a_hook_is_given_what_follows_its_name(
    run_hook: Callable[..., str], tmp_path: Path
) -> None:
    (tmp_path / "a_hook.py").write_text("import sys\nprint(sys.argv[1:])")
    assert (
        run_hook("run_guard.py", {}, str(tmp_path / "a_hook.py"), "one", "two")
        == "['one', 'two']\n"
    )


@pytest.mark.parametrize("folder", ["", str(run_guard.HOOKS) + "/"])
def test_a_hook_is_named_by_its_file_or_its_whole_path(
    run_hook: Callable[..., str], folder: str
) -> None:
    assert run_hook("run_guard.py", {"tool_name": "Edit"}, f"{folder}guard_agent.py") == ""
