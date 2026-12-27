import argparse
import contextlib
import fcntl
import functools
import itertools
import json
import re
import subprocess
import sys
import time
from collections.abc import Callable, Container, Iterable, Iterator, Sequence
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from typing import Any

from git_diffs import added_lines, moved_line, moved_path
from job_logs import Failure, Gap, Report, bare_name, failure_details
from job_logs import found_failures, function_name, kind, may_stand_for, reports_in, stand_in
from workflow_triggers import Filters, push_filter, watched

POLL_SECONDS = 60
FIRST_RETRY_SECONDS = 15
FIRST_RUN_SECONDS = 300
HISTORY = 5
RETRIES = 4
JOB_PAGES = (100, 50, 25, 5, 1)
FAILED = {"failure", "timed_out", "startup_failure", "action_required"}
WHOLE = {"success", "failure"}
ENDED = {*WHOLE, "cancelled"}
TIERS = (
    "assert-coverage-unit-tests",
    "assert-coverage-integration-tests",
    "assert-coverage-e2e-tests",
)
EXCEPTED = TIERS[:2]
EARLIER = "an earlier push"
DECISION = "needs decision"
RESEARCHED = "## What each related clause gives"
WAITING = "## Failures that wait on it"
WAITING_ITEM = re.compile(r"^- `([^`]+)`", re.MULTILINE)
TEST_JOB = re.compile(
    r"^(?:run-)?(?:supplemental-e2e-tests?|unit-tests?|integration-tests?|sv-tests)(?:-|$)"
)
SCRIPT_TEST_PREFIX = "test-"
SHARD = "-shard-"
SCRIPT_DECIDER = "determine-which-script-tests-to-run"
SCRIPT_VERDICT = re.compile(r"^([a-z0-9-]+)=(untested|passed)$")
STAMP = re.compile(r"^\S+Z ")
RECORD = "judge_run.json"
LOCK = "judge_run.lock"
GATED_LOCK = "deltahdl_run.lock"
SUPERSEDED = 3
CANCELLED = 6
UNJUDGED = (SUPERSEDED, CANCELLED)
OUT_OF_TIME = "has exceeded the maximum execution time"
WORKFLOWS = ".github/workflows"
TRACKING = "refs/remotes/origin/main"
BRANCH = "main"
GATED = "deltahdl"
WORD = re.compile(r"\w+")
PLAIN_WORD = re.compile(r"[A-Za-z][a-z]*")
Job = dict[str, Any]
Run = dict[str, Any]


def say(text: str) -> None:
    print(text, flush=True)


def run(arguments: Sequence[str], stdin: str | None = None) -> str:
    for number in range(RETRIES):
        result = subprocess.run(
            arguments, input=stdin, capture_output=True, text=True, errors="replace", check=False
        )
        if result.returncode == 0:
            return result.stdout
        if number + 1 < RETRIES:
            time.sleep(FIRST_RETRY_SECONDS * 2 ** number)
    raise RuntimeError(
        f"{' '.join(arguments[:4])} failed {RETRIES} times, the last with exit status "
        f"{result.returncode}: {result.stderr.strip()[:300]}"
    )


def parsed(text: str, what: str) -> Any:
    try:
        return json.loads(text)
    except ValueError as error:
        raise RuntimeError(f"{what} printed what is not JSON ({error}): {text[:200]!r}") from error


def gh_json(arguments: Sequence[str]) -> Any:
    return parsed(run(["gh", *arguments]), f"gh {' '.join(arguments[:3])}")


def attempt(arguments: Sequence[str]) -> tuple[str | None, str | None]:
    result = subprocess.run(
        arguments, capture_output=True, text=True, errors="replace", check=False
    )
    if result.returncode == 0:
        return result.stdout, None
    return None, f"exit status {result.returncode}: {result.stderr.strip()[:300]}"


def jobs_of(slug: str, run_id: int) -> list[Job]:
    jobs: list[Job] = []
    sizes = list(JOB_PAGES)
    while True:
        size = sizes[0]
        asked = f"per_page={size}&page={len(jobs) // size + 1}"
        arguments = ["gh", "api", f"repos/{slug}/actions/runs/{run_id}/jobs?{asked}",
                     "--jq", "[.jobs[] | {id, name, status, conclusion}]"]
        listing, failure = (run(arguments), None) if len(sizes) == 1 else attempt(arguments)
        if listing is None:
            sizes.pop(0)
            say(
                f"GitHub refused a page of {size} jobs of run {run_id} ({failure}); asking for"
                f" {sizes[0]} at a time."
            )
            continue
        page = parsed(listing, f"the page of {size} jobs of run {run_id} after {len(jobs)}")
        jobs.extend(page)
        if len(page) < size:
            return jobs


def job_log(slug: str, job_id: int) -> list[str]:
    token = run(["gh", "auth", "token"]).strip()
    address = f"https://api.github.com/repos/{slug}/actions/jobs/{job_id}/logs"
    text = run(["curl", "-sSfL", "-H", "@-", address], stdin=f"Authorization: Bearer {token}\n")
    return [STAMP.sub("", line) for line in text.splitlines()]


def runs_of(sha: str) -> list[Run]:
    runs: list[Run] = gh_json(["run", "list", "--commit", sha, "--limit", "50",
                               "--json", "databaseId,workflowName,status,conclusion"])
    runs.sort(key=lambda entry: entry["databaseId"])
    return list({entry["workflowName"]: entry for entry in runs}.values())


def notes_on(slug: str, job_id: int) -> list[str]:
    asked = f"repos/{slug}/check-runs/{job_id}/annotations?per_page=100"
    return [note["message"] for note in gh_json(["api", asked])]


def pushes() -> list[str]:
    return run(["git", "reflog", "show", "--format=%H", TRACKING]).split()


def pushed_files(sha: str) -> list[str]:
    pushed = pushes()
    if sha not in pushed:
        raise RuntimeError(
            f"{sha} is not in the reflog of {TRACKING}, so the files its push changed are unknown"
        )
    position = pushed.index(sha)
    if position + 1 == len(pushed):
        raise RuntimeError(
            f"the reflog of {TRACKING} holds nothing from before {sha}, so the files its push"
            " changed are unknown"
        )
    return run(
        ["git", "diff", "-z", "--name-only", "--no-renames", pushed[position + 1], sha]
    ).split("\0")[:-1]


def workflows(sha: str) -> dict[str, Filters | None]:
    found: dict[str, Filters | None] = {}
    for name in run(["git", "ls-tree", "-z", "--name-only", f"{sha}:{WORKFLOWS}"]).split("\0"):
        if not name.endswith((".yml", ".yaml")):
            continue
        path = f"{WORKFLOWS}/{name}"
        try:
            title, push = push_filter(run(["git", "show", f"{sha}:{path}"]), path)
        except RuntimeError as error:
            raise RuntimeError(f"{path} at {sha[:9]}: {error}") from error
        found[title] = push
    return found


def watching(sha: str, held: dict[str, Filters | None]) -> dict[str, list[str]]:
    files = pushed_files(sha)
    matched = {title: watched(push, BRANCH, files) for title, push in held.items()}
    return {title: paths for title, paths in matched.items() if paths}


def started_since(sha: str, newest: str) -> set[str]:
    pushed = pushes()
    later = pushed[pushed.index(newest):pushed.index(sha)]
    return {title for push in later for title in watching(push, workflows(push))}


def wait_for_runs(sha: str, expected: Iterable[str]) -> tuple[list[Run], list[str]]:
    waited = 0
    while True:
        runs = runs_of(sha)
        missing = sorted(set(expected) - {entry["workflowName"] for entry in runs})
        if (runs and not missing) or waited >= FIRST_RUN_SECONDS:
            return runs, missing
        time.sleep(20)
        waited += 20


def is_ancestor(older: str, newer: str) -> bool:
    result = subprocess.run(["git", "merge-base", "--is-ancestor", older, newer],
                            capture_output=True, text=True, errors="replace", check=False)
    if result.returncode in (0, 1):
        return result.returncode == 0
    raise RuntimeError(
        f"git merge-base --is-ancestor {older} {newer} exited with status {result.returncode}: "
        f"{result.stderr.strip()[:300]}"
    )


def earlier_runs(sha: str) -> list[Run]:
    runs = gh_json(["run", "list", "--branch", BRANCH, "--workflow", GATED, "--status", "completed",
                    "--limit", "40", "--json", "databaseId,headSha,conclusion"])
    return [
        entry
        for entry in runs
        if entry["headSha"] != sha
        and entry["conclusion"] in ENDED
        and is_ancestor(entry["headSha"], sha)
    ]


@functools.cache
def finished_jobs(slug: str, run_id: int) -> list[Job]:
    return jobs_of(slug, run_id)


def preexisting(slug: str, earlier: Iterable[Run]) -> set[str]:
    whole = (entry for entry in earlier if entry["conclusion"] in WHOLE)
    last = list(itertools.islice(whole, HISTORY))
    if len(last) < HISTORY:
        return set()
    failing: set[str] | None = None
    failed_once: set[str] = set()
    for entry in last:
        jobs = finished_jobs(slug, entry["databaseId"])
        failed = {job["name"] for job in jobs if job["conclusion"] in FAILED}
        endings = {job["name"]: job["conclusion"] for job in jobs}
        skipped = {name for name, ending in endings.items()
                   if ending == "skipped" and not stand_in(name, endings)}
        failed_once |= failed
        names = failed | skipped
        failing = names if failing is None else failing & names
    return (failing or set()) & failed_once


def gate_reports(slug: str, job: Job) -> tuple[list[Report], list[str]]:
    return reports_in(job_log(slug, job["id"]))


def gate_measured(slug: str, job: Job) -> bool:
    if job["conclusion"] not in FAILED:
        return bool(job["conclusion"] == "success")
    return not gate_reports(slug, job)[1]


def coverage_base(slug: str, sha: str, earlier: Iterable[Run]) -> str:
    for entry in earlier:
        jobs = finished_jobs(slug, entry["databaseId"])
        if jobs and all(gate_measured(slug, job) for job in jobs if job["name"] in TIERS):
            return str(entry["headSha"])
    return f"{sha}~1"


class Push:
    def __init__(self, sha: str, base: str) -> None:
        self.sha = sha
        self.added, self.text = added_lines(run(["git", "diff", "-U0", base, sha]))

    def adds_function(self, name: str, path: str) -> bool:
        pattern = re.compile(rf"\b{re.escape(name)}\s*\(")
        return pattern.search("\n".join(self.text.get(path, []))) is not None

    def adds(self, report: Report) -> bool:
        if report.path is None:
            raise RuntimeError(
                f"a coverage gate names no file in {report.said!r}, so whether {self.sha} added"
                " what it reports cannot be told"
            )
        if report.line is None:
            return self.adds_function(bare_name(report.function), report.path)
        return report.line in self.added.get(report.path, set())


def new_gaps(push: Push, gate: str, reports: Iterable[Report]) -> list[Gap]:
    return [
        Gap(gate, report.said, report.function, report.path, report.line, push.sha, push.sha)
        for report in reports
        if push.adds(report)
    ]


def place_at(gap: Gap, sha: str) -> tuple[str | None, int | None] | None:
    if gap.path is None:
        return None, None
    asked = ["git", "diff", "-z", "--name-status", "--find-renames", gap.sha, sha]
    path = moved_path(gap.path, run(asked))
    if path is None:
        return None
    if gap.line is None:
        return path, None
    asked = ["git", "diff", "-U0", f"{gap.sha}:{gap.path}", f"{sha}:{path}"]
    line = moved_line(gap.line, run(asked))
    return (path, line) if line else None


def still_reported(push: Push, gap: Gap, reports: Iterable[Report]) -> Gap | None:
    place = place_at(gap, push.sha)
    if place is None:
        return None
    path, line = place
    for report in reports:
        if report.line != line or kind(report) != kind(gap):
            continue
        if path is not None and report.path != path:
            continue
        if line is not None or report.function == gap.function:
            return replace(
                gap, said=report.said, function=report.function, path=report.path, line=line,
                sha=push.sha,
            )
    return None


@dataclass(frozen=True)
class Issue:
    number: int
    labels: frozenset[str]
    text: str
    waiting: frozenset[str] = frozenset()

    def names(self, name: str) -> bool:
        before, after = r"(?<![\w./~-])(?<!::)", r"(?![\w-]|[./]\w|::)"
        if PLAIN_WORD.fullmatch(name):
            called = re.search(rf"{before}{name}\(", self.text)
            return f"`{name}`" in self.text or called is not None
        whole = rf"{before}{re.escape(name)}{after}"
        return name in self.text and re.search(whole, self.text) is not None


def waiting_names(body: str) -> frozenset[str]:
    section = f"\n{body}".partition(f"\n{WAITING}")[2].partition("\n## ")[0]
    return frozenset(" ".join(name.split()) for name in WAITING_ITEM.findall(section))


def open_issues() -> list[Issue]:
    asked = ["issue", "list", "--state", "open", "--limit", "10000"]
    return [
        Issue(
            entry["number"],
            frozenset(label["name"] for label in entry["labels"]),
            " ".join(f"{entry['title']}\n{entry['body']}".split()),
            waiting_names(entry["body"]),
        )
        for entry in gh_json([*asked, "--json", "number,title,body,labels"])
    ]


def by_word(issues: Iterable[Issue]) -> dict[str, list[Issue]]:
    found: dict[str, list[Issue]] = {}
    for issue in issues:
        for word in set(WORD.findall(issue.text)):
            found.setdefault(word, []).append(issue)
    return found


@dataclass(frozen=True)
class Stop:
    name: str
    said: str
    charged: str
    whole: bool
    waits: tuple[Issue, ...] = ()


@dataclass
class Record:
    sha: str | None = None
    failures: list[Failure] = field(default_factory=list)
    gaps: list[Gap] = field(default_factory=list)

    def red(self) -> bool:
        return bool(self.gaps) or any(not failure.excused for failure in self.failures)

    def stops(self, reported: dict[str, list[Report]]) -> list[Stop]:
        failures = [
            Stop(failure.name, failure.said, failure.charged,
                 not failure.job or failure.name == failure.job)
            for failure in self.failures
        ]
        gaps = [
            Stop(function_name(gap.function), str(gap), gap.charged, False) for gap in self.gaps
        ]
        charged = {
            (gap.gate, gap.said, path) for gap in self.gaps for path in (gap.path, None)
        }
        older = [
            Stop(function_name(report.function), f"{gate}: {report}", EARLIER, False)
            for gate, reports in reported.items()
            for report in reports
            if (gate, report.said, report.path) not in charged
        ]
        return failures + gaps + older


def record_path() -> Path:
    folder = run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"])
    return Path(folder.strip()) / RECORD


@contextlib.contextmanager
def watch_held(path: Path) -> Iterator[None]:
    with path.open("w") as held:
        try:
            fcntl.flock(held, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            say(f"Waiting for {path}, which another judge_run.py holds until its run ends.")
            fcntl.flock(held, fcntl.LOCK_EX)
        yield


def read_record(path: Path) -> Record:
    try:
        held = json.loads(path.read_text())
        return Record(
            held["sha"],
            [Failure(**failure) for failure in held["failures"]],
            [
                Gap(**{key: told for key, told in gap.items() if key != "name"})
                for gap in held["gaps"]
            ],
        )
    except FileNotFoundError:
        return Record()
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        raise RuntimeError(
            f"{path}, the record of what earlier pushes were judged red for, cannot be read"
            f" ({type(error).__name__}: {error}); mend it by hand, then judge again"
        ) from error


def write_record(path: Path, record: Record, stops: Iterable[Stop] = ()) -> None:
    held = asdict(record)
    for gap in held["gaps"]:
        gap["name"] = function_name(gap["function"])
    held["stops"] = [
        {"name": stop.name, "said": stop.said, "charged": stop.charged,
         "waits": {f"#{issue.number}": sorted(issue.labels) for issue in stop.waits}}
        for stop in stops
    ]
    partial = path.with_name(f"{path.name}.partial")
    partial.write_text(json.dumps(held, indent=2) + "\n")
    partial.replace(path)


@dataclass
class Endings:
    failures: list[Failure] = field(default_factory=list)
    standing: list[Failure] = field(default_factory=list)
    coverage: list[Job] = field(default_factory=list)
    replaced: list[str] = field(default_factory=list)
    cancelled: list[str] = field(default_factory=list)

    def jobs(self, excused: bool) -> list[str]:
        told = (it.job or it.name for it in self.failures if it.excused is excused)
        return list(dict.fromkeys(told))


@dataclass(frozen=True)
class Lookups:
    known: Callable[[], set[str]]
    issues: Callable[[], dict[str, list[Issue]]]


class Watch:
    def __init__(
        self,
        slug: str,
        sha: str,
        find_known: Callable[[], set[str]],
        find_issues: Callable[[], list[Issue]],
    ) -> None:
        self.slug = slug
        self.sha = sha
        self.lookups = Lookups(
            functools.cache(find_known), functools.cache(lambda: by_word(find_issues()))
        )
        self.reported: set[int] = set()
        self.ended = Endings()
        self.endings: dict[tuple[str, str], str] = {}
        self.decider: Job | None = None

    def judge(self, entry: Run, job: Job) -> None:
        self.reported.add(job["id"])
        workflow, name = entry["workflowName"], job["name"]
        if name in TIERS:
            self.ended.coverage.append(job)
            say(
                f"Coverage gate failed: {name}; judged against the lines this push added once the"
                " run ends, and each gap it reports stops a push."
            )
        elif name in self.lookups.known():
            say(f"Already failing on main (failed in each of main's last {HISTORY} runs), but each"
                f" failure stops a push: {name} (job {job['id']}, run {entry['databaseId']})")
            self.charge(workflow, name, job, excused=True)
        else:
            say(f"FAILED: {name} (job {job['id']}, run {entry['databaseId']})")
            self.charge(workflow, name, job, excused=False)

    def charge(self, workflow: str, name: str, job: Job, excused: bool) -> None:
        lines = job_log(self.slug, job["id"])
        for line in failure_details(lines):
            say(f"    {line}")
        self.ended.failures += found_failures(workflow, name, lines, self.sha, excused)

    def listing(self, name: str) -> list[Issue]:
        last = WORD.findall(name)[-1:]
        short = name.removeprefix("delta::")
        return [
            issue for word in last for issue in self.lookups.issues().get(word, [])
            if issue.names(name) or issue.names(short)
        ]

    def with_waits(self, stops: Iterable[Stop]) -> list[Stop]:
        return [
            stop if stop.whole else replace(
                stop,
                waits=tuple(i for i in self.listing(stop.name) if stop.name in i.waiting),
            )
            for stop in stops
        ]

    def deciding(self, stop: Stop) -> list[Issue]:
        if stop.whole:
            return []
        return [
            issue for issue in self.listing(stop.name)
            if DECISION in issue.labels and issue not in stop.waits
        ]

    def sweep(self, runs: Iterable[Run]) -> None:
        for entry in runs:
            jobs = jobs_of(self.slug, entry["databaseId"])
            for job in jobs:
                self.note(entry["workflowName"], job)
                finished = job["status"] == "completed" and job["id"] not in self.reported
                if finished and job["conclusion"] in FAILED:
                    self.judge(entry, job)
            self.note_run(entry, jobs)

    def note_run(self, entry: Run, jobs: Sequence[Job]) -> None:
        workflow, ending = entry["workflowName"], entry["conclusion"]
        if entry["status"] != "completed" or (workflow, "") in self.endings:
            return
        failed = {job["name"] for job in jobs if job["conclusion"] in FAILED}
        cut = [job for job in jobs if job["conclusion"] == "cancelled"]
        self.endings[(workflow, "")] = "success" if failed else ending
        if ending == "cancelled":
            return
        split = {name.partition(SHARD)[0] for name in failed if SHARD in name}
        for job in cut:
            if job["name"].partition(SHARD)[0] not in split:
                say(f"{job['name']} was cancelled while its run went on, which GitHub does to a job"
                    " that runs out of time, so it counts as failed.")
                self.judge(entry, job)
        if ending in FAILED and not failed and not cut:
            name = f"{workflow}.yml"
            said = f"its run {entry['databaseId']} ended in {ending} and lists no failed job"
            self.ended.failures.append(Failure(workflow, "", name, said, self.sha))
            say(f"FAILED: {name}: {said}")

    def note_cancelled(self, finished: Iterable[Run]) -> None:
        cancelled = [entry for entry in finished if entry["conclusion"] == "cancelled"]
        again = started_since(self.sha, pushes()[0]) if cancelled else set()
        for entry in cancelled:
            if entry["workflowName"] in again:
                self.ended.replaced.append(entry["workflowName"])
            else:
                self.explain(entry)

    def explain(self, entry: Run) -> None:
        number = entry["databaseId"]
        cut = [job for job in finished_jobs(self.slug, number) if job["conclusion"] == "cancelled"]
        noted = {job["id"]: notes_on(self.slug, job["id"]) for job in cut}
        late = [job for job in cut if any(OUT_OF_TIME in note for note in noted[job["id"]])]
        for job in late:
            say(f"{job['name']} ran out of time, as GitHub notes on it, so it counts as failed.")
            self.judge(entry, job)
            del noted[job["id"]]
        if noted or not late:
            told = dict.fromkeys(repr(note) for notes in noted.values() for note in notes)
            self.ended.cancelled.append(
                f"Run {number} of {entry['workflowName']} was cancelled and no newer push started"
                f" it again (GitHub notes {', '.join(told) or 'nothing'})."
            )

    def note(self, workflow: str, job: Job) -> None:
        if job["status"] != "completed":
            return
        self.endings[(workflow, job["name"])] = job["conclusion"]
        if job["name"] == SCRIPT_DECIDER:
            self.decider = job

    def forget(self, titles: Container[str]) -> None:
        self.ended.failures = [it for it in self.ended.failures if it.workflow not in titles]
        self.ended.coverage = [] if GATED in titles else self.ended.coverage
        self.decider = None if GATED in titles else self.decider
        self.endings = {at: ending for at, ending in self.endings.items() if at[0] not in titles}

    def tests(self) -> dict[str, str]:
        return {
            name: ending
            for (workflow, name), ending in self.endings.items()
            if name and workflow not in self.ended.replaced
            and (ending == "cancelled" or TEST_JOB.match(name)
                 or name.startswith(SCRIPT_TEST_PREFIX))
        }

    def script_verdicts(self) -> dict[str, str]:
        if self.decider is None or self.decider["conclusion"] != "success":
            return {}
        found = (SCRIPT_VERDICT.match(line) for line in job_log(self.slug, self.decider["id"]))
        return {SCRIPT_TEST_PREFIX + match.group(1): match.group(2) for match in found if match}

    def unpassed_tests(self) -> list[str]:
        verdicts = self.script_verdicts()
        return sorted(name for name, conclusion in self.tests().items()
                      if conclusion != "success" and name not in self.ended.jobs(excused=False)
                      and verdicts.get(name, "untested") == "untested")

    def skipped_behind_tier_gates(self, unpassed: Iterable[str]) -> bool:
        return (bool(self.ended.coverage) and not self.ended.jobs(excused=True)
                and all(self.tests()[name] == "skipped" for name in unpassed))


@dataclass
class Coverage:
    new: list[Gap] = field(default_factory=list)
    carried: list[Gap] = field(default_factory=list)
    own: list[Failure] = field(default_factory=list)
    judged: list[str] = field(default_factory=list)
    reported: dict[str, list[Report]] = field(default_factory=dict)


def last_reports(slug: str, gate: str, watch: Watch, earlier: Iterable[Run]) -> list[Report]:
    if watch.endings.get((GATED, gate)) == "success":
        return []
    for entry in earlier:
        for job in finished_jobs(slug, entry["databaseId"]):
            if job["name"] != gate or job["conclusion"] not in {*FAILED, "success"}:
                continue
            reports, own = gate_reports(slug, job) if job["conclusion"] in FAILED else ([], [])
            if not own:
                return reports
    say(
        f"NOT MEASURED: no finished run of {GATED} on {BRANCH} shows what {gate} reports, so any"
        " gap it has is missing from the failures listed."
    )
    return []


def judge_coverage(
    slug: str, sha: str, watch: Watch, earlier: Iterable[Run], charged: Iterable[Gap]
) -> Coverage:
    result = Coverage(
        carried=[gap for gap in charged if watch.endings.get((GATED, gap.gate)) != "success"]
    )
    if not watch.ended.coverage:
        return result
    push = Push(sha, coverage_base(slug, sha, earlier))
    for job in watch.ended.coverage:
        reports, own = gate_reports(slug, job)
        result.judged.append(job["name"])
        result.own += [Failure(GATED, job["name"], job["name"], said, sha) for said in own]
        if not own:
            result.reported[job["name"]] = reports
            held = [
                still_reported(push, gap, reports) if gap.gate == job["name"] else gap
                for gap in result.carried
            ]
            result.carried = [gap for gap in held if gap]
        known = {str(gap) for gap in result.carried}
        result.new += [gap for gap in new_gaps(push, job["name"], reports) if str(gap) not in known]
    return result


def why_gone(
    failure: Failure, watch: Watch, titles: Container[str], runs: Iterable[Run]
) -> str | None:
    if failure.workflow not in titles:
        return f"no workflow is named {failure.workflow} any more"
    listed = {at[1]: ending for at, ending in watch.endings.items() if at[0] == failure.workflow}
    endings = {ending for name, ending in listed.items() if may_stand_for(name, failure.job)}
    if failure.workflow not in {it["workflowName"] for it in runs if it["conclusion"] in WHOLE}:
        return None
    if not endings:
        return f"{failure.workflow} has no job {failure.job} any more"
    other = stand_in(failure.job, listed) if endings == {"skipped"} else None
    return f"all of its work was done by {other} and passed" if other else None


def still_failing(
    charged: Iterable[Failure],
    watch: Watch,
    judged: Iterable[str],
    titles: Container[str],
    runs: Sequence[Run],
) -> list[Failure]:
    settled = {(failure.workflow, failure.job) for failure in watch.ended.failures
               if not failure.excused}
    settled |= {(GATED, gate) for gate in judged}
    settled |= {place for place, ending in watch.endings.items() if ending == "success"}
    replaced = settled | {(failure.workflow, failure.job) for failure in watch.ended.failures}
    left = [
        failure for failure in charged
        if (failure.workflow, failure.job) not in (replaced if failure.excused else settled)
    ]
    verdicts = watch.script_verdicts() if left else {}
    standing = []
    for failure in left:
        gone = why_gone(failure, watch, titles, runs)
        if gone:
            say(f"DROPPED: {failure.name}, charged to {failure.charged}, because {gone}.")
        elif failure.workflow != GATED or verdicts.get(failure.job) != "passed":
            standing.append(failure)
    return standing


def red(sha: str, watch: Watch, coverage: Coverage) -> Record:
    failures = watch.ended.failures + coverage.own + watch.ended.standing
    return Record(sha, failures, coverage.new + coverage.carried)


def say_decisions(stops: Iterable[Stop], watch: Watch) -> None:
    for stop in stops:
        for issue in stop.waits:
            say(
                f"WAITS ON #{issue.number}: {stop.name}: {stop.said}; it stops a push unless"
                f" autopilot skips one of its labels: {', '.join(sorted(issue.labels)) or 'none'}."
            )
        named = watch.deciding(stop) if stop.charged != EARLIER else []
        if named:
            listed = ", ".join(f"#{issue.number}" for issue in named)
            say(
                f"A DECISION IS OPEN IN {listed}: {stop.name}: {stop.said}; it stops a push like"
                f" any other failure, since no section '{WAITING}' there lists it."
            )
        for issue in [*named, *(held for held in stop.waits if DECISION in held.labels)]:
            if RESEARCHED not in issue.text:
                say(f"RESEARCH #{issue.number}: its body has no section '{RESEARCHED}'.")


def outside_the_gates(stops: Iterable[Stop]) -> list[Stop]:
    gaps = tuple(f"{gate}: " for gate in EXCEPTED)
    return [
        stop for stop in stops if stop.name not in EXCEPTED and not stop.said.startswith(gaps)
    ]


def say_names(stops: Sequence[Stop], watch: Watch) -> None:
    if not stops:
        return
    first = outside_the_gates(stops)
    if first:
        say(
            "The fixes of these come first and go out alone, and once they are pushed other work"
            " goes on without waiting for a run. The commit that fixes one names it, written as it"
            " stands here, and .claude/hooks/guard_bash.py refuses a push with a commit that"
            " changes src/, test/src/ or lib/cpp/ and names none. An open issue listed beside one"
            " joins the push that fixes it with Refs #N; file an issue for each problem that has"
            " none, but never for a lint error:"
        )
    else:
        say(
            "No other job is listed as failing, so the next batch of these gaps may begin, in the"
            " issues already started before any other. The commit that closes one names it, written"
            " as it stands here; a commit that fixes something else names none. A batch works"
            " towards GAP_AIM in .claude/hooks/rules.py, or all of them when fewer are listed, and"
            " goes out with fewer when there is a reason, which the user is told. An open issue"
            " listed beside one joins the push that closes it with Refs #N; file an issue for each"
            " problem that has none:"
        )
    for name in sorted({stop.name for stop in first or stops}):
        issues = ", ".join(f"#{number}" for number in sorted(
            issue.number for issue in watch.listing(name)
        ))
        say(f"  {name}" + (f"  (open issue {issues} lists it)" if issues else ""))
    if first and len(first) < len(stops):
        say(
            f"The {len(stops) - len(first)} failure(s) of {' and '.join(EXCEPTED)} wait until a run"
            f" passes every other job; each is under stops in {RECORD}."
        )


def say_open(sha: str, watch: Watch, coverage: Coverage) -> None:
    for failure in watch.ended.standing:
        say(
            f"FAILURE STILL OPEN, FIRST CHARGED TO {failure.charged}: {failure.name}:"
            f" {failure.said}; these runs do not show it passing"
        )
    for gap in coverage.carried:
        unseen = "" if gap.sha == sha else "; these runs did not measure it again"
        say(f"COVERAGE GAP STILL OPEN, FIRST CHARGED TO {gap.charged}: {gap}{unseen}")


def cut_short(sha: str, place: str, ended: Endings) -> int:
    if not ended.cancelled:
        say(f"VERDICT: SUPERSEDED ({place}): a newer push started {', '.join(ended.replaced)}"
            " again; judge that push's runs.")
        return SUPERSEDED
    say(f"VERDICT: CANCELLED ({place}): {' '.join(ended.cancelled)}")
    say(
        "Next: close no issue on this push; each stays open until a run that ends by itself is"
        " judged. Where a note names a person, tell the user and leave it to them to start the run"
        " again; otherwise start it again with gh run rerun and its number. Then judge"
        f" {sha} again."
    )
    return CANCELLED


def verdict(sha: str, runs: Sequence[Run], watch: Watch, coverage: Coverage) -> int:
    ended = watch.ended
    whole = [entry for entry in runs if entry["workflowName"] not in ended.replaced]
    run_ids = ", ".join(str(entry["databaseId"]) for entry in whole or runs)
    place = f"runs {run_ids}" if run_ids else "no run"
    for gap in coverage.new:
        say(f"COVERAGE GAP ON A LINE THIS PUSH ADDED: {gap}")
    for failure in coverage.own:
        say(f"COVERAGE TIER CHECK FAILED: {failure.job}: {failure.said}")
    say_open(sha, watch, coverage)
    if (ended.cancelled or runs and not whole) and not ended.jobs(excused=False):
        return cut_short(sha, place, ended)
    if whole and ended.replaced:
        place += f"; judged with the newer push: {', '.join(ended.replaced)}"
    listed = red(sha, watch, coverage)
    stops = watch.with_waits(listed.stops(coverage.reported))
    say_decisions(stops, watch)
    if listed.red():
        say(f"VERDICT: RED ({place})")
        if ended.cancelled:
            say(" ".join(ended.cancelled))
        say(
            "Next: read each failing test's expected and actual values above, trace each through"
            " the code to the line that produced the actual value, and fix every one listed below"
            " that the next push can take, whichever push it was charged to. Each stays listed"
            " until a run shows it fixed, and every issue this push meant to finish stays open."
            if outside_the_gates(stops) else
            "Next: close each open issue the last pushes name whose own problem this run shows"
            " solved, no gap it lists still reported and none on a line its commits added. Then"
            " finish the others: while an issue that a commit of this run names is open, the hooks"
            " refuse work on deltahdl for one not started."
        )
        say_names(stops, watch)
        return 1
    unpassed = watch.unpassed_tests()
    if unpassed and not watch.skipped_behind_tier_gates(unpassed):
        code = untested(place, watch, unpassed)
        say_names(stops, watch)
        return code
    if unpassed:
        gates = ", ".join(job["name"] for job in ended.coverage)
        say(f"{len(unpassed)} test job(s) were skipped behind only the tier coverage gates "
            f"({gates}), which counts as a success.")
    say(f"VERDICT: CLEAN ({place})")
    if stops:
        say(
            "The failures below keep no issue open, but CI does not pass while they stand: once the"
            " issues this push finished are closed, fix them before anything else."
        )
        say_names(stops, watch)
    if not run_ids:
        return 0
    say(
        "Next, for each issue this push finished whose tests these runs ran: check that every test"
        f" it lists is in the tree at {sha} under its plain name; rewrite its body, ticking each"
        " case and saying what the fix did; close it with gh issue close N --reason completed"
        f" --comment naming each commit and run {run_ids}; read the state back with gh issue view N"
        " --json state."
    )
    return 0


def untested(place: str, watch: Watch, unpassed: Sequence[str]) -> int:
    ended = watch.ended
    excused = ended.jobs(excused=True) + [job["name"] for job in ended.coverage]
    say(f"{len(unpassed)} job(s) did not pass, every one listed:")
    for name in unpassed:
        say(f"  {watch.tests()[name]}: {name}")
    say(f"Excused failures they waited behind: {', '.join(excused) or 'none'}")
    say(f"VERDICT: TESTS DID NOT PASS ({place})")
    say(
        "Next: close no issue on this run. Every issue this push meant to finish stays open until a"
        " run whose test jobs all pass. Make the excused failures above pass where the code can;"
        " where one is a gate the user is deciding about, report it to the user and leave the"
        " issues open."
    )
    return 4


def no_run(sha: str, expected: dict[str, list[str]], missing: Sequence[str]) -> int:
    for title in missing:
        say(
            f"{title} watches {', '.join(expected[title][:5])}, which this push changed, and"
            f" started no run of {sha} within five minutes."
        )
    say(f"VERDICT: NO RUN ({', '.join(missing)})")
    say(
        f"Next: close no issue on this push. While main is still at {sha}, start each workflow"
        f" above with gh workflow run <its file> --ref main and judge {sha} again; if it still"
        " starts no run, report that to the user."
    )
    return 5


def follow(sha: str, watch: Watch, runs: list[Run], free: Callable[[], None]) -> list[Run]:
    seen = ", ".join(str(entry["databaseId"]) for entry in runs)
    while True:
        runs = runs_of(sha)
        if not runs:
            raise RuntimeError(f"gh run list printed no run of {sha} after runs {seen} had started")
        going = {entry["workflowName"] for entry in runs if entry["status"] != "completed"}
        if GATED not in going:
            free()
        watch.sweep(runs)
        if not going:
            return runs
        time.sleep(POLL_SECONDS)


def settle(place: Path, watch: Watch, finished: list[Run], earlier: list[Run]) -> int:
    sha, record = watch.sha, read_record(place)
    later = record.sha not in (None, sha) and is_ancestor(sha, str(record.sha))
    newest = str(record.sha) if later else sha
    again = started_since(sha, newest)
    alone = [entry for entry in finished if entry["workflowName"] not in again]
    if later and alone:
        titles = ", ".join(sorted(entry["workflowName"] for entry in alone))
        say(f"The later push {newest} is judged already and did not run {titles} again, so {place}"
            " takes what these runs show of that and of nothing else.")
        watch.forget(again)
        finished = alone
    elif later:
        say(f"The later push {newest} is judged already, so {place} stays as it is.")
        record = Record()
    watch.note_cancelled(finished)
    coverage = judge_coverage(watch.slug, sha, watch, earlier, record.gaps)
    watch.ended.standing = still_failing(
        record.failures, watch, coverage.judged, workflows(newest), finished
    )
    finished_before = earlier_runs(newest) if later else earlier
    for gate in TIERS:
        if gate not in coverage.reported:
            coverage.reported[gate] = last_reports(watch.slug, gate, watch, finished_before)
    code = verdict(sha, finished, watch, coverage)
    if (alone or not later) and (code not in UNJUDGED or record.sha):
        record = red(str(record.sha) if code in UNJUDGED else newest, watch, coverage)
        write_record(place, record, watch.with_waits(record.stops(coverage.reported)))
    return code


def judge(sha: str, place: Path) -> int:
    read_record(place)
    slug = run(["gh", "repo", "view", "--json", "nameWithOwner", "-q", ".nameWithOwner"]).strip()
    say(f"Watching the runs of {sha}.")
    expected = watching(sha, workflows(sha))
    with contextlib.ExitStack() as held:
        if GATED in expected:
            held.enter_context(watch_held(place.with_name(GATED_LOCK)))
        runs, missing = wait_for_runs(sha, expected)
        if missing:
            return no_run(sha, expected, missing)
        if not runs:
            say("No workflow watches a file this push changed, and none started in five minutes.")
        earlier = earlier_runs(sha)
        watch = Watch(slug, sha, lambda: preexisting(slug, earlier), open_issues)
        finished = follow(sha, watch, runs, held.close) if runs else []
    return settle(place, watch, finished, earlier)


def main() -> int:
    parser = argparse.ArgumentParser(prog="judge_run.py")
    parser.add_argument("sha", nargs="?")
    args = parser.parse_args()
    sha = args.sha or run(["git", "rev-parse", "HEAD"]).strip()
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        say(f"ERROR: {sha!r} is not a full 40-character SHA; pass \"$(git rev-parse HEAD)\".")
        return 2
    place = record_path()
    with watch_held(place.with_name(LOCK)):
        return judge(sha, place)


if __name__ == "__main__":
    sys.exit(main())
