from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest


@pytest.mark.parametrize("command", [
    "rm -r src; git commit -am a",
    "cp -r /elsewhere src; git commit -am a",
    "cp -r /elsewhere src; git add src; git commit -m a",
    "cp -r /elsewhere test/src; git add test && git commit -m a",
])
def test_a_folder_the_command_changes_before_its_commit_is_held_to_the_clauses(
    reasons: Callable[..., str], declare: Callable[..., dict[str, Any]], command: str
) -> None:
    declare("6.18")
    assert "does not cite the declared §6.18" in reasons(command)


@pytest.mark.parametrize("command", [
    "sed -i '' s/0/1/ $F; git commit -am a",
    "cd $D; sed -i '' s/0/1/ main.cpp; cd /repository; git commit -am a",
    "git apply /no/such.patch; git add src; git commit -m a",
])
def test_a_commit_after_a_write_the_hook_cannot_tell_is_refused(
    reasons: Callable[..., str], declare: Callable[..., dict[str, Any]], repository: Path,
    command: str,
) -> None:
    declare("6.18")
    said = reasons(command.replace("/repository", str(repository)))
    assert said.startswith("The hook cannot tell w")


@pytest.mark.parametrize("command", [
    "rm -r docs; git commit -am a",
    "sed -i '' s/0/1/ README.md; git commit -am a",
    "echo a > /elsewhere/$F; git commit -am a",
])
def test_a_commit_after_a_write_elsewhere_goes_through(
    reasons: Callable[..., str], command: str
) -> None:
    assert not reasons(command)
