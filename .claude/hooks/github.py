import json
import subprocess
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

ASKING_SECONDS = 6
DELAYS = (1, 2)
Answer = dict[str, Any]


class Unanswered(RuntimeError):
    pass


def gh(root: Path, *arguments: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["gh", *arguments],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
        timeout=ASKING_SECONDS,
    )


def failed(done: subprocess.CompletedProcess[str]) -> ValueError:
    return ValueError(f"gh exited with status {done.returncode}: {done.stderr.strip()[:300]}")


def ask(root: Path, asked: str) -> Answer:
    query = (
        "query($owner: String!, $name: String!)"
        f" {{ repository(owner: $owner, name: $name) {{ {asked} }} }}"
    )
    done = gh(
        root, "api", "graphql", "-F", "owner={owner}", "-F", "name={repo}", "-f", f"query={query}"
    )
    told = json.loads(done.stdout) if done.stdout.strip() else {}
    found: Answer | None = (told.get("data") or {}).get("repository")
    unknown = all(error.get("type") == "NOT_FOUND" for error in told.get("errors", []))
    if found is None or not unknown:
        raise failed(done)
    return found


def until_told[Told](question: Callable[[], Told]) -> Told:
    delays = iter(DELAYS)
    while True:
        try:
            return question()
        except (OSError, subprocess.TimeoutExpired, ValueError) as error:
            delay = next(delays, None)
            if delay is None:
                raise Unanswered(
                    "GitHub did not say what comes first or which runs go on"
                    f" ({len(DELAYS) + 1} tries, the last ending in {type(error).__name__}:"
                    f" {error}), so this waits. Try again once gh answers."
                ) from error
        time.sleep(delay)


def told_of(root: Path, asked: str) -> Answer:
    return until_told(lambda: ask(root, asked))
