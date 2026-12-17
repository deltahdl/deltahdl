import argparse
import functools
import json
import re
import subprocess
import sys
import time
from collections.abc import Callable, Container, Iterable, Sequence
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from typing import Any

from workflow_triggers import Filters, indent, push_filter, watched

POLL_SECONDS = 60
FIRST_RETRY_SECONDS = 15
FIRST_RUN_SECONDS = 300
HISTORY = 5
RETRIES = 4
JOB_PAGES = (100, 50, 25, 5, 1)
DETAIL_LINES = 80
FAILED = {"failure", "timed_out", "startup_failure", "action_required"}
WHOLE = {"success", "failure"}
TIERS = (
    "assert-coverage-unit-tests",
    "assert-coverage-integration-tests",
    "assert-coverage-e2e-tests",
)
ALLOWED_TO_FAIL = frozenset({"assert-cpp-definition-is-used-in-src"})
TEST_JOB = re.compile(
    r"^(?:run-)?(?:supplemental-e2e-tests?|unit-tests?|integration-tests?|sv-tests)(?:-|$)"
)
SCRIPT_TEST_PREFIX = "test-"
SCRIPT_DECIDER = "determine-which-script-tests-to-run"
SCRIPT_VERDICT = re.compile(r"^([a-z0-9-]+)=(untested|passed)$")
STAMP = re.compile(r"^\S+Z ")
GAP = re.compile(
    r"##\[error\](?:line (\d+) of |the condition at (\d+):\d+ in )(.+?) "
    r"(?:is reached by no|is never (?:true|false) under)"
)
OPERATOR = re.compile(r"\boperator(?:\(\)|<=>|<<(?=[(<])|>>|->\*?|[<>]=?)")
HIDDEN = str.maketrans("<>()", "\ue000\ue001\ue002\ue003")
SHOWN = {ord(hidden): shown for shown, hidden in zip("<>()", "\ue000\ue001\ue002\ue003")}
LEFT_OUT = re.compile(r"##\[error\]the \w+ export leaves out (.+?), which")
TEST_RUN = re.compile(r"\[ RUN      \] (\S+)")
TEST_FAILED = re.compile(r"\[  FAILED  \] (\S+?)(?:, where .+)? \(\d+ ms\)")
CTEST_FAILED = re.compile(r"^\t *((\d+) - (.+) \((?!(?:Disabled|Skipped)\))[^()]+\))")
RUNNER_FAILED = re.compile(r"^  (?:\x1b\[31m)?(?:FAIL|TIMEOUT)(?:\x1b\[0m)?: (.+)$")
HEADER = re.compile(
    r"^\s*(?!(?:return|else|case|throw|delete|new|goto|co_return)\b)"
    r"[\w:<>*&,\s]*?[\w>*&]\s+[*&]?([~\w:]+)\s*\("
)
NOT_FUNCTIONS = {
    "if",
    "for",
    "while",
    "switch",
    "catch",
    "sizeof",
    "alignof",
    "decltype",
    "static_assert",
}
COMPILER = re.compile(r"\S+\.(?:c|cc|cpp|h|hpp|py|sv):\d+(?::\d+)?: (?:fatal error|error|warning):")
TEST_BLOCK_LINES = 40
HUNK = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
PLACE = re.compile(r"^(line |the condition at )\d+")
RECORD = "judge_run.json"
SUPERSEDED = 3
WORKFLOWS = ".github/workflows"
TRACKING = "refs/remotes/origin/main"
BRANCH = "main"
GATED = "deltahdl"
UNEXPANDED = re.compile(r"\$\{\{.*?\}\}")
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
        arguments = [
            "gh",
            "api",
            f"repos/{slug}/actions/runs/{run_id}/jobs?per_page={size}&page={len(jobs) // size + 1}",
            "--jq",
            "[.jobs[] | {id, name, status, conclusion}]",
        ]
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
    text = run(
        [
            "curl",
            "-sSfL",
            "-H",
            "@-",
            f"https://api.github.com/repos/{slug}/actions/jobs/{job_id}/logs",
        ],
        stdin=f"Authorization: Bearer {token}\n",
    )
    return [STAMP.sub("", line) for line in text.splitlines()]


def runs_of(sha: str) -> list[Run]:
    runs: list[Run] = gh_json(["run", "list", "--commit", sha, "--limit", "50",
                               "--json", "databaseId,workflowName,status,conclusion"])
    return runs


def pushed_files(sha: str) -> list[str]:
    pushed = run(["git", "reflog", "show", "--format=%H", TRACKING]).split()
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
        ["git", "diff", "--name-only", "--no-renames", pushed[position + 1], sha]
    ).splitlines()


def workflows(sha: str) -> dict[str, Filters | None]:
    found: dict[str, Filters | None] = {}
    for name in run(["git", "ls-tree", "--name-only", f"{sha}:{WORKFLOWS}"]).split():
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
    runs = gh_json([
        "run",
        "list",
        "--branch",
        BRANCH,
        "--workflow",
        GATED,
        "--status",
        "completed",
        "--limit",
        "40",
        "--json",
        "databaseId,headSha,conclusion",
    ])
    return [
        entry
        for entry in runs
        if entry["headSha"] != sha
        and entry["conclusion"] in ("success", "failure")
        and is_ancestor(entry["headSha"], sha)
    ]


@functools.cache
def finished_jobs(slug: str, run_id: int) -> list[Job]:
    return jobs_of(slug, run_id)


def preexisting(slug: str, earlier: Sequence[Run]) -> set[str]:
    if len(earlier) < HISTORY:
        return set()
    failing: set[str] | None = None
    failed_once: set[str] = set()
    for entry in earlier[:HISTORY]:
        jobs = finished_jobs(slug, entry["databaseId"])
        failed = {job["name"] for job in jobs if job["conclusion"] in FAILED}
        skipped = {job["name"] for job in jobs if job["conclusion"] == "skipped"}
        failed_once |= failed
        names = failed | skipped
        failing = names if failing is None else failing & names
    return (failing or set()) & failed_once


@dataclass(frozen=True)
class Report:
    said: str
    function: str
    line: int | None


def gate_reports(slug: str, job: Job) -> tuple[list[Report], list[str]]:
    reports: list[Report] = []
    own: list[str] = []
    for line in job_log(slug, job["id"]):
        _, marked, said = line.partition("##[error]")
        gap, left = GAP.search(line), LEFT_OUT.search(line)
        if gap:
            reports.append(Report(said, gap.group(3), int(gap.group(1) or gap.group(2))))
        elif left:
            reports.append(Report(said, left.group(1), None))
        elif marked and not said.startswith("Process completed with exit code"):
            own.append(said)
    if not reports and not own:
        own.append("it failed without reporting anything, so it measured nothing")
    return reports, own


def gate_measured(slug: str, job: Job) -> bool:
    if job["conclusion"] not in FAILED:
        return bool(job["conclusion"] == "success")
    return not gate_reports(slug, job)[1]


def coverage_base(slug: str, sha: str, earlier: Iterable[Run]) -> str:
    for entry in earlier:
        jobs = finished_jobs(slug, entry["databaseId"])
        if all(gate_measured(slug, job) for job in jobs if job["name"] in TIERS):
            return str(entry["headSha"])
    return f"{sha}~1"


def hunk(line: str) -> tuple[int, int, int, int]:
    found = HUNK.match(line)
    if found is None:
        raise RuntimeError(f"git diff printed {line!r}, a place judge_run.py does not read")
    old, lost, new, gained = found.groups()
    return int(old), int(lost or "1"), int(new), int(gained or "1")


def added_lines(base: str, sha: str) -> tuple[dict[str, set[int]], dict[str, list[str]]]:
    diff = run(["git", "diff", "-U0", base, sha])
    added: dict[str, set[int]] = {}
    text: dict[str, list[str]] = {}
    path = None
    for line in diff.splitlines():
        if line.startswith("+++ "):
            path = line[6:] if line.startswith("+++ b/") else None
            if path:
                added.setdefault(path, set())
                text.setdefault(path, [])
        elif path and line.startswith("@@"):
            _, _, start, count = hunk(line)
            added[path].update(range(start, start + count))
        elif path and line.startswith("+"):
            text[path].append(line[1:])
    return added, text


def function_name(signature: str) -> str:
    text = re.sub(r"\[abi:\w+\]|\(anonymous namespace\)::", "", signature)
    text = OPERATOR.sub(lambda found: found.group().translate(HIDDEN), text)
    while (outer := re.sub(r"<[^<>]*>", "", text)) != text:
        text = outer
    return re.sub(r"^.* (?<!operator )", "", text.split("(", 1)[0]).translate(SHOWN)


def bare_name(signature: str) -> str:
    return function_name(signature).split("::")[-1]


def gtest_failures(lines: list[str]) -> dict[str, list[str]]:
    blocks: dict[str, list[str]] = {}
    started: dict[str, int] = {}
    for index, line in enumerate(lines):
        began = TEST_RUN.search(line)
        if began:
            started[began.group(1)] = index
            continue
        failed = TEST_FAILED.search(line)
        if failed and failed.group(1) in started:
            blocks[failed.group(1)] = lines[started.pop(failed.group(1)):index + 1]
    return blocks


def ctest_failures(lines: list[str]) -> dict[str, list[str]]:
    printed: dict[str, list[str]] = {}
    for line in lines:
        printed.setdefault(line.partition(": ")[0], []).append(line)
    blocks = {}
    for found in filter(None, map(CTEST_FAILED.match, lines)):
        listed, number, name = found.groups()
        own = printed.get(number, [])
        blocks[name] = next(iter(gtest_failures(own).values()), [*own, listed])
    return blocks


def runner_failures(lines: list[str]) -> dict[str, list[str]]:
    blocks: dict[str, list[str]] = {}
    block: list[str] = []
    for line in lines:
        failed = RUNNER_FAILED.match(line)
        if failed:
            block = blocks[failed.group(1)] = []
        elif not line.startswith("    "):
            block = []
        block.append(line)
    return blocks


def failed_tests(lines: list[str]) -> dict[str, list[str]]:
    return ctest_failures(lines) or gtest_failures(lines) or runner_failures(lines)


def failure_details(lines: list[str]) -> list[str]:
    blocks = failed_tests(lines)
    if not blocks:
        return [line for line in lines if "##[error]" in line or COMPILER.search(line)][
            :DETAIL_LINES
        ]
    names = [f"{len(blocks)} failed test(s), every one listed:"] + [f"  {name}" for name in blocks]
    share = max(12, min(TEST_BLOCK_LINES, DETAIL_LINES // len(blocks)))
    details = []
    for block in blocks.values():
        details += block if len(block) <= share else block[:share - 1] + ["    …", block[-1]]
    return names + details[:DETAIL_LINES]


TYPE_BODY = re.compile(r"^\s*(?:template\s*<.*>\s*)?(?:class|struct|union|enum)\b[^;(]*$")


def header_name(line: str) -> str | None:
    found = HEADER.match(line)
    if not found or line.rstrip().endswith(";"):
        return None
    name = found.group(1).split("::")[-1]
    return None if name in NOT_FUNCTIONS else name


def enclosing_function(source: str, number: int) -> str | None:
    lines = source.splitlines()
    target = min(number, len(lines)) - 1
    while target >= 0 and not lines[target].strip():
        target -= 1
    if target < 0:
        return None
    own = header_name(lines[target])
    if own:
        return own
    depth = indent(lines[target])
    if lines[target].strip().startswith("}"):
        depth += 1
    for line in reversed(lines[:target]):
        stripped = line.strip()
        if not stripped or stripped.startswith(("//", "#", "}")):
            continue
        if indent(line) >= depth:
            continue
        depth = indent(line)
        if TYPE_BODY.match(line):
            return ""
        name = header_name(line)
        if name:
            return name
        if depth == 0:
            return None
    return None


NOT_CODE = re.compile(
    r"\"(?:\\.|[^\"\\\n])*\"|'(?:\\.|[^'\\\n])*'|//[^\n]*|/\*.*?\*/|^[ \t]*#[^\n]*",
    re.DOTALL | re.MULTILINE,
)
STATEMENT = re.compile(r"\s*(?:else\s+)?(?:if|for|while|switch|catch)\b")


@functools.cache
def open_bodies(source: str) -> list[list[str]]:
    code = NOT_CODE.sub(lambda found: re.sub(r"[^\n]", " ", found.group()), source)
    bodies: list[list[str]] = []
    opened: list[str] = []
    header = ""
    for line in code.splitlines(keepends=True):
        bodies.append(list(opened))
        for letter in line:
            if letter == "{":
                opened.append(header)
                bodies[-1].append(header)
            elif letter == "}" and opened:
                opened.pop()
            header = "" if letter in "{};" else header + letter
    return bodies


def encloses(source: str, number: int, pattern: re.Pattern[str]) -> bool:
    return any(
        pattern.search(header) and not STATEMENT.match(header)
        for header in open_bodies(source)[number - 1]
    )


def measured(path: str) -> bool:
    return path.endswith((".cpp", ".h")) and not re.search(r"\b(?:test|third_party)/", path)


class Push:
    def __init__(self, sha: str, base: str) -> None:
        self.sha = sha
        self.added, self.text = added_lines(base, sha)
        self.sources: dict[str, str] = {}

    def source(self, path: str) -> str:
        if path not in self.sources:
            self.sources[path] = run(["git", "show", f"{self.sha}:{path}"])
        return self.sources[path]

    def holds(self, path: str, number: int, signature: str) -> bool:
        found = enclosing_function(self.source(path), number)
        if found is None:
            name = re.compile(rf"\b{re.escape(bare_name(signature))}\s*\(")
            return encloses(self.source(path), number, name)
        return bool(found and re.search(rf"(?:^|::|\s){re.escape(found)}\s*[<(]", signature))

    def gap_file(self, number: int, signature: str) -> str | None:
        for path, numbers in self.added.items():
            if number in numbers and measured(path) and self.holds(path, number, signature):
                return path
        return None

    def adds_function(self, name: str) -> bool:
        pattern = re.compile(rf"\b{re.escape(name)}\s*\(")
        return any(pattern.search("\n".join(lines)) for lines in self.text.values())


@dataclass(frozen=True)
class Gap:
    gate: str
    said: str
    function: str
    path: str | None
    line: int | None
    sha: str
    charged: str

    def __str__(self) -> str:
        return f"{self.gate}: {self.said}" + (f" [{self.path}]" if self.path else "")


def new_gaps(push: Push, gate: str, reports: Iterable[Report]) -> list[Gap]:
    found = []
    for report in reports:
        if report.line is None:
            path, added = None, push.adds_function(bare_name(report.function))
        else:
            path = push.gap_file(report.line, report.function)
            added = path is not None
        if added:
            found.append(
                Gap(gate, report.said, report.function, path, report.line, push.sha, push.sha)
            )
    return found


def moved_path(path: str, older: str, newer: str) -> str | None:
    for line in run(
        ["git", "diff", "--name-status", "--find-renames", older, newer]
    ).splitlines():
        status, old, *new = line.split("\t")
        if old == path:
            return None if status == "D" else [path, *new][-1]
    return path


def moved_line(number: int, older: str, newer: str) -> int | None:
    shift = 0
    for line in run(["git", "diff", "-U0", older, newer]).splitlines():
        if not line.startswith("@@"):
            continue
        start, lost, _, gained = hunk(line)
        if number < start + max(lost, 1):
            return None if lost and number >= start else number + shift
        shift += gained - lost
    return number + shift


def kind(report: Report | Gap) -> str:
    return PLACE.sub(r"\1", report.said.replace(report.function, "", 1))


def place_at(gap: Gap, sha: str) -> tuple[str | None, int | None] | None:
    if gap.path is None or gap.line is None:
        return None, None
    path = moved_path(gap.path, gap.sha, sha)
    line = moved_line(gap.line, f"{gap.sha}:{gap.path}", f"{sha}:{path}") if path else None
    return (path, line) if line else None


def still_reported(push: Push, gap: Gap, reports: Iterable[Report]) -> Gap | None:
    place = place_at(gap, push.sha)
    if place is None:
        return None
    path, line = place
    for report in reports:
        if report.line != line or kind(report) != kind(gap):
            continue
        if report.function == gap.function or (
            path and line and push.holds(path, line, report.function)
        ):
            return replace(
                gap, said=report.said, function=report.function, path=path, line=line, sha=push.sha
            )
    return None


@dataclass(frozen=True)
class Failure:
    workflow: str
    job: str
    name: str
    said: str
    charged: str


@dataclass
class Record:
    sha: str | None = None
    failures: list[Failure] = field(default_factory=list)
    gaps: list[Gap] = field(default_factory=list)

    def names(self) -> list[str]:
        failing = {failure.name for failure in self.failures}
        return sorted(failing | {function_name(gap.function) for gap in self.gaps})


def record_path() -> Path:
    folder = run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"])
    return Path(folder.strip()) / RECORD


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


def write_record(path: Path, record: Record) -> None:
    held = asdict(record)
    for gap in held["gaps"]:
        gap["name"] = function_name(gap["function"])
    partial = path.with_name(f"{path.name}.partial")
    partial.write_text(json.dumps(held, indent=2) + "\n")
    partial.replace(path)


@dataclass
class Endings:
    failed: list[str] = field(default_factory=list)
    failures: list[Failure] = field(default_factory=list)
    standing: list[Failure] = field(default_factory=list)
    coverage: list[Job] = field(default_factory=list)
    cancelled: list[str] = field(default_factory=list)
    excused: list[str] = field(default_factory=list)


class Watch:
    def __init__(self, slug: str, sha: str, find_known: Callable[[], set[str]]) -> None:
        self.slug = slug
        self.sha = sha
        self.known = functools.cache(find_known)
        self.reported: set[int] = set()
        self.ended = Endings()
        self.endings: dict[tuple[str, str], str] = {}
        self.decider: Job | None = None

    def judge(self, entry: Run, job: Job) -> None:
        self.reported.add(job["id"])
        workflow, name = entry["workflowName"], job["name"]
        if job["conclusion"] == "cancelled":
            self.ended.cancelled.append(name)
        elif name in TIERS:
            self.ended.coverage.append(job)
            say(
                f"Coverage gate failed: {name}; judged against the lines this push added once the"
                " run ends."
            )
        elif name in ALLOWED_TO_FAIL:
            self.ended.excused.append(name)
            say(f"Allowed to fail: {name}.")
        elif name in self.known():
            self.ended.excused.append(name)
            say(f"Already failing on main: {name} (failed in each of main's last {HISTORY} runs).")
        else:
            self.ended.failed.append(name)
            say(f"FAILED: {name} (job {job['id']}, run {entry['databaseId']})")
            lines = job_log(self.slug, job["id"])
            for line in failure_details(lines):
                say(f"    {line}")
            self.ended.failures += [
                Failure(workflow, name, test, f"the test failed in {name}", self.sha)
                for test in failed_tests(lines)
            ] or [Failure(workflow, name, name, f"the job failed in {workflow}", self.sha)]

    def sweep(self, runs: Iterable[Run]) -> None:
        for entry in runs:
            jobs = jobs_of(self.slug, entry["databaseId"])
            for job in jobs:
                self.note(entry["workflowName"], job)
                finished = job["status"] == "completed" and job["id"] not in self.reported
                if finished and (job["conclusion"] in FAILED or job["conclusion"] == "cancelled"):
                    self.judge(entry, job)
            self.note_run(entry, {job["conclusion"] for job in jobs})

    def note_run(self, entry: Run, endings: set[str | None]) -> None:
        workflow, ending = entry["workflowName"], entry["conclusion"]
        if entry["status"] != "completed" or (workflow, "") in self.endings:
            return
        self.endings[(workflow, "")] = "success" if endings & FAILED else ending
        if ending in FAILED and not endings & {*FAILED, "cancelled"}:
            said = f"its run {entry['databaseId']} ended in {ending} and lists no failed job"
            self.ended.failed.append(workflow)
            self.ended.failures.append(Failure(workflow, "", workflow, said, self.sha))
            say(f"FAILED: {workflow}: {said}")

    def note(self, workflow: str, job: Job) -> None:
        if job["status"] != "completed":
            return
        self.endings[(workflow, job["name"])] = job["conclusion"]
        if job["name"] == SCRIPT_DECIDER:
            self.decider = job

    def tests(self) -> dict[str, str]:
        return {
            name: ending
            for (_, name), ending in self.endings.items()
            if TEST_JOB.match(name) or name.startswith(SCRIPT_TEST_PREFIX)
        }

    def script_verdicts(self) -> dict[str, str]:
        if self.decider is None or self.decider["conclusion"] != "success":
            return {}
        found = (SCRIPT_VERDICT.match(line) for line in job_log(self.slug, self.decider["id"]))
        return {SCRIPT_TEST_PREFIX + match.group(1): match.group(2) for match in found if match}

    def unpassed_tests(self) -> list[str]:
        verdicts = self.script_verdicts()
        return sorted(name for name, conclusion in self.tests().items()
                      if conclusion != "success" and name not in self.ended.failed
                      and verdicts.get(name, "untested") == "untested")

    def skipped_behind_allowed(self, unpassed: Iterable[str]) -> bool:
        return (bool(self.ended.excused or self.ended.coverage)
                and all(name in ALLOWED_TO_FAIL for name in self.ended.excused)
                and all(self.tests()[name] == "skipped" for name in unpassed))


@dataclass
class Coverage:
    new: list[Gap] = field(default_factory=list)
    carried: list[Gap] = field(default_factory=list)
    own: list[Failure] = field(default_factory=list)
    judged: list[str] = field(default_factory=list)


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
            held = [
                still_reported(push, gap, reports) if gap.gate == job["name"] else gap
                for gap in result.carried
            ]
            result.carried = [gap for gap in held if gap]
        known = {str(gap) for gap in result.carried}
        result.new += [gap for gap in new_gaps(push, job["name"], reports) if str(gap) not in known]
    return result


def may_stand_for(listed: str, job: str) -> bool:
    parts = [re.escape(part) for part in UNEXPANDED.split(listed)]
    return re.fullmatch(".*".join(parts) + r"(?: \(.+\))?", job) is not None


def why_gone(
    failure: Failure, watch: Watch, titles: Container[str], runs: Iterable[Run]
) -> str | None:
    if failure.workflow not in titles:
        return f"no workflow is named {failure.workflow} any more"
    ended = {entry["workflowName"] for entry in runs if entry["conclusion"] in WHOLE}
    listed = [name for workflow, name in watch.endings if workflow == failure.workflow]
    if failure.workflow in ended and not any(may_stand_for(name, failure.job) for name in listed):
        return f"{failure.workflow} has no job {failure.job} any more"
    return None


def still_failing(
    charged: Iterable[Failure],
    watch: Watch,
    judged: Iterable[str],
    titles: Container[str],
    runs: Sequence[Run],
) -> list[Failure]:
    settled = {(failure.workflow, failure.job) for failure in watch.ended.failures}
    settled |= {(GATED, gate) for gate in judged}
    settled |= {place for place, ending in watch.endings.items() if ending == "success"}
    left = [failure for failure in charged if (failure.workflow, failure.job) not in settled]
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


def say_names(record: Record) -> None:
    say(
        "The commits of that push name every one of these, each written as it stands here, or"
        " .claude/hooks/guard_bash.py refuses the push:"
    )
    for name in record.names():
        say(f"  {name}")


def say_open(sha: str, watch: Watch, coverage: Coverage) -> None:
    for failure in watch.ended.standing:
        say(
            f"FAILURE STILL OPEN, FIRST CHARGED TO {failure.charged}: {failure.name}:"
            f" {failure.said}; these runs do not show it passing"
        )
    for gap in coverage.carried:
        unseen = "" if gap.sha == sha else "; these runs did not measure it again"
        say(f"COVERAGE GAP STILL OPEN, FIRST CHARGED TO {gap.charged}: {gap}{unseen}")


def verdict(sha: str, runs: Iterable[Run], watch: Watch, coverage: Coverage) -> int:
    run_ids = ", ".join(str(entry["databaseId"]) for entry in runs)
    place = f"runs {run_ids}" if run_ids else "no run"
    for gap in coverage.new:
        say(f"COVERAGE GAP ON A LINE THIS PUSH ADDED: {gap}")
    for failure in coverage.own:
        say(f"COVERAGE TIER CHECK FAILED: {failure.job}: {failure.said}")
    say_open(sha, watch, coverage)
    if watch.ended.cancelled and not watch.ended.failed:
        say(
            f"VERDICT: SUPERSEDED ({place}): a newer push cancelled"
            f" {len(watch.ended.cancelled)} job(s); judge that push's runs."
        )
        return SUPERSEDED
    listed = red(sha, watch, coverage)
    if listed.failures or listed.gaps:
        say(f"VERDICT: RED ({place})")
        say(
            "Next: read each failing test's expected and actual values above, trace each through"
            " the code to the line that produced the actual value, and fix them all, with every"
            " failure and coverage gap above whichever push it was charged to, in a push of its own"
            " before any other work. Every issue this push meant to finish stays open."
        )
        say_names(listed)
        return 1
    unpassed = watch.unpassed_tests()
    if unpassed and not watch.skipped_behind_allowed(unpassed):
        return untested(run_ids, watch, unpassed)
    if unpassed:
        allowed = [job["name"] for job in watch.ended.coverage] + watch.ended.excused
        say(f"{len(unpassed)} test job(s) were skipped behind only the jobs allowed to fail "
            f"({', '.join(allowed)}), which counts as a success.")
    say(f"VERDICT: CLEAN ({place})")
    if not run_ids:
        return 0
    say(
        "Next, for each issue this push finished: check that every test it lists is in the tree at"
        f" {sha} under its plain name; rewrite its body, ticking each case and saying what the fix"
        " did; close it with gh issue close N --reason completed --comment naming each commit and"
        f" run {run_ids}; read the state back with gh issue view N --json state."
    )
    return 0


def untested(run_ids: str, watch: Watch, unpassed: Sequence[str]) -> int:
    excused = watch.ended.excused + [job["name"] for job in watch.ended.coverage]
    say(f"{len(unpassed)} test job(s) did not pass, every one listed:")
    for name in unpassed:
        say(f"  {watch.tests()[name]}: {name}")
    say(f"Excused failures they waited behind: {', '.join(excused) or 'none'}")
    say(f"VERDICT: TESTS DID NOT PASS (runs {run_ids})")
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


def early_red(sha: str, watch: Watch, coverage: Coverage) -> int:
    say_open(sha, watch, coverage)
    say(f"VERDICT: RED, EARLY ({len(watch.ended.failed)} job(s) failed while the run goes on)")
    say(
        "Next: trace each failure above now. Before pushing the fix, judge the whole run with"
        f" python3 .claude/scripts/judge_run.py --whole {sha}, and fix every failure it reports in"
        " one push of its own."
    )
    say_names(red(sha, watch, coverage))
    return 1


def follow(sha: str, watch: Watch, runs: list[Run], whole: bool) -> list[Run] | None:
    seen = ", ".join(str(entry["databaseId"]) for entry in runs)
    while True:
        runs = runs_of(sha)
        if not runs:
            raise RuntimeError(f"gh run list printed no run of {sha} after runs {seen} had started")
        watch.sweep(runs)
        if all(entry["status"] == "completed" for entry in runs):
            return runs
        if watch.ended.failed and not whole:
            return None
        time.sleep(POLL_SECONDS)


def judge(sha: str, whole: bool) -> int:
    place = record_path()
    read_record(place)
    slug = run(["gh", "repo", "view", "--json", "nameWithOwner", "-q", ".nameWithOwner"]).strip()
    say(f"Watching the runs of {sha}.")
    held = workflows(sha)
    expected = watching(sha, held)
    runs, missing = wait_for_runs(sha, expected)
    if missing:
        return no_run(sha, expected, missing)
    if not runs:
        say("No workflow watches a file this push changed, and none started within five minutes.")
    earlier = earlier_runs(sha) if runs else []
    watch = Watch(slug, sha, lambda: preexisting(slug, earlier))
    finished = follow(sha, watch, runs, whole) if runs else []
    record = read_record(place)
    later = record.sha not in (None, sha) and is_ancestor(sha, str(record.sha))
    if later:
        say(f"The later push {record.sha} is judged already, so {place} stays as it is.")
        record = Record()
    coverage = Coverage(carried=record.gaps)
    if finished is not None:
        coverage = judge_coverage(slug, sha, watch, earlier, record.gaps)
    watch.ended.standing = still_failing(
        record.failures, watch, coverage.judged, held, finished or []
    )
    if finished is None:
        code = early_red(sha, watch, coverage)
    else:
        code = verdict(sha, finished, watch, coverage)
    if code != SUPERSEDED and not later:
        write_record(place, red(sha, watch, coverage))
    return code


def main() -> int:
    parser = argparse.ArgumentParser(prog="judge_run.py")
    parser.add_argument("sha", nargs="?")
    parser.add_argument("--whole", action="store_true")
    args = parser.parse_args()
    sha = args.sha or run(["git", "rev-parse", "HEAD"]).strip()
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        say(f"ERROR: {sha!r} is not a full 40-character SHA; pass \"$(git rev-parse HEAD)\".")
        return 2
    return judge(sha, args.whole)


if __name__ == "__main__":
    sys.exit(main())
