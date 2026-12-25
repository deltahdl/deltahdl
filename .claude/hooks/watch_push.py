import fcntl
import json
import subprocess
import sys
import time
from collections.abc import Iterable
from pathlib import Path
from typing import Any

import red_runs
import rules

TRACKING = "refs/remotes/origin/main"
PUSHED = "update by push"
JUDGE = "judge"
VERDICT = "VERDICT: "
LIMIT = 18000
START_SECONDS = 300
POLL_SECONDS = 30
RETRY_SECONDS = (15, 30, 60)
FINE = ("", "success", "skipped", "neutral", "cancelled")
CANCELS = "Cancel the run"
SUPERSEDED = f"{VERDICT}SUPERSEDED"
SHOWN_JOBS = 12
SHOWN_TEXT = 8000


def gh(root: Path, *arguments: str) -> Any:
    said = ""
    for pause in (*RETRY_SECONDS, 0):
        done = subprocess.run(
            ["gh", *arguments], cwd=root, check=False,
            capture_output=True, text=True, errors="replace"
        )
        if done.returncode == 0:
            return json.loads(done.stdout)
        said = f"exit status {done.returncode}: {done.stderr.strip()[:300]}"
        time.sleep(pause)
    raise RuntimeError(
        f"gh {' '.join(arguments[:3])} failed {len(RETRY_SECONDS) + 1} times, the last with {said}"
    )


def next_push(root: Path, reported: str) -> str | None:
    entries = rules.git(root, "reflog", "show", "--format=%H %gs", TRACKING).splitlines()
    made = [sha for sha, _, action in (entry.partition(" ") for entry in entries)
            if action == PUSHED]
    left = made[:made.index(reported)] if reported in made else made[:1]
    return left[-1] if left else None


def run_number(root: Path, workflow: str, sha: str) -> str | None:
    started = time.monotonic()
    while True:
        found = gh(
            root, "run", "list", "--commit", sha, "--workflow", workflow, "--limit", "1",
            "--json", "databaseId"
        )
        if found:
            return str(found[0]["databaseId"])
        if time.monotonic() - started >= START_SECONDS:
            return None
        time.sleep(POLL_SECONDS)


def leave_note(note: Path, sha: str, told: Iterable[str]) -> None:
    names = [line.rpartition(": ")[0] for line in told]
    draft = note.with_suffix(".part")
    draft.write_text(json.dumps({"sha": sha, "names": names}))
    draft.replace(note)


def ending(job: dict[str, Any]) -> str:
    said, steps = str(job["conclusion"]), job["steps"]
    stopped_its_run = said == "cancelled" and any(
        step["name"] == CANCELS and step["conclusion"] not in ("", "skipped") for step in steps
    ) and any(step["conclusion"] == "failure" for step in steps)
    return "failure" if stopped_its_run else said


def failed(root: Path, workflow: str, sha: str, note: Path, ends: float) -> str | None:
    number = run_number(root, workflow, sha)
    if number is None:
        return None
    note.unlink(missing_ok=True)
    run = f"Run {number} of {workflow} for the push of {sha}"
    while time.monotonic() < ends:
        seen = gh(root, "run", "view", number, "--json", "status,conclusion,jobs")
        ended = [
            f"{job['name']}: {ending(job)}"
            for job in seen["jobs"]
            if ending(job) not in FINE
        ]
        told = [line for line in ended if not line.startswith(red_runs.GAPS)]
        if told:
            leave_note(note, sha, told)
            more = len(told) - SHOWN_JOBS
            return "\n".join([
                f"{run} has failed jobs:",
                *(f"  {line}" for line in told[:SHOWN_JOBS]),
                *([f"  and {more} more"] if more > 0 else []),
                "Read their logs and write the fix now. This watch has ended, so a job of the run"
                " that fails later is told by the verdict of judge_run.py.",
            ])
        if seen["status"] == "completed":
            if ended or seen["conclusion"] in FINE:
                return None
            return f"{run} ended as {seen['conclusion']} and lists no failed job: read why."
        time.sleep(POLL_SECONDS)
    return f"{run} outlasts the {LIMIT} seconds of a watch, and nothing watches it any longer."


def verdict(root: Path, folder: Path, sha: str, ends: float) -> str | None:
    report = folder / f"{JUDGE}.txt"
    with report.open("w") as written:
        done = subprocess.run(
            [sys.executable, ".claude/scripts/judge_run.py", sha],
            cwd=root,
            stdout=written,
            stderr=subprocess.STDOUT,
            timeout=ends - time.monotonic(),
            check=False,
        )
    text = report.read_text(errors="replace")
    if SUPERSEDED in text and next_push(root, sha) is not None:
        return None
    shown = text[text.rfind(VERDICT):][:SHOWN_TEXT] if VERDICT in text else text[-SHOWN_TEXT:]
    return (
        f"judge_run.py has ended with exit status {done.returncode} for the push of {sha}. All it"
        f" printed is in {report}, and this is its end:\n{shown}"
    )


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    name, root = sys.argv[1], rules.project_dir(data)
    folder = red_runs.record_path(root).with_name(red_runs.WATCHED)
    folder.mkdir(exist_ok=True)
    note = folder / f"{name}{red_runs.NOTE}"
    ends = time.monotonic() + LIMIT
    said: str | None = None
    with (folder / name).open("a+") as mark:
        try:
            fcntl.flock(mark, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        mark.seek(0)
        sha = next_push(root, mark.read())
        while sha is not None and said is None:
            try:
                said = (
                    verdict(root, folder, sha, ends)
                    if name == JUDGE
                    else failed(root, name, sha, note, ends)
                )
            finally:
                mark.truncate(0)
                mark.write(sha)
                mark.flush()
            sha = next_push(root, sha)
    if said:
        sys.exit(said)


if __name__ == "__main__":
    main()
