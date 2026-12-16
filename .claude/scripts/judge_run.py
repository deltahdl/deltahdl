import argparse
import functools
import json
import re
import subprocess
import sys
import time
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field
from typing import Any

POLL_SECONDS = 60
FIRST_RETRY_SECONDS = 15
FIRST_RUN_SECONDS = 300
HISTORY = 5
RETRIES = 4
JOB_PAGES = (100, 50, 25, 5, 1)
DETAIL_LINES = 80
FAILED = {"failure", "timed_out", "startup_failure", "action_required"}
TIERS = (
    "assert-coverage-unit-tests",
    "assert-coverage-integration-tests",
    "assert-coverage-e2e-tests",
)
ALLOWED_TO_FAIL = frozenset({"assert-cpp-definition-is-used-src"})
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
TEST_FAILED = re.compile(r"\[  FAILED  \] (\S+) \(\d+ ms\)")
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
HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")
WORKFLOWS = ".github/workflows"
TRACKING = "refs/remotes/origin/main"
BRANCH = "main"
UNREAD_GLOB = re.compile(r"[?+\[\]!]|\s#")
Entry = tuple[str, list[str]]
Filters = tuple[list[str], list[str]]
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


def indent(line: str) -> int:
    return len(line) - len(line.lstrip())


def mapping(lines: Iterable[str]) -> dict[str, Entry]:
    lines = [
        line
        for line in lines
        if line.strip() and not line.lstrip().startswith("#") and line.strip() != "---"
    ]
    depth = min((indent(line) for line in lines), default=0)
    found: dict[str, Entry] = {}
    key = ""
    for line in lines:
        if indent(line) > depth:
            found[key][1].append(line)
            continue
        name, colon, value = line.strip().partition(":")
        if not colon:
            raise RuntimeError(
                f"the line {line.strip()!r} is not a key, which judge_run.py does not read"
            )
        key = name.strip().strip("'\"")
        found[key] = (value.strip(), [])
    return found


def patterns(entry: Entry, what: str) -> list[str]:
    value, nested = entry
    if value:
        raise RuntimeError(
            f"its push {what} are written inline ({value}), which judge_run.py does not read"
        )
    found = []
    for line in nested:
        text = line.strip()
        if not text.startswith("- "):
            raise RuntimeError(f"its push {what} hold {text!r}, which is not a list item")
        found.append(text[2:].strip().strip("'\""))
    unread = [pattern for pattern in found if UNREAD_GLOB.search(pattern)]
    if unread:
        raise RuntimeError(
            f"its push {what} hold {', '.join(unread)}, a form judge_run.py does not read"
        )
    return found


def push_filter(text: str, path: str) -> tuple[str, Filters | None]:
    top = mapping(text.splitlines())
    if "on" not in top or top["on"][0]:
        raise RuntimeError("it has no on: block of events, the only form judge_run.py reads")
    title = top["name"][0].strip("'\"") if "name" in top else path
    events = mapping(top["on"][1])
    if "push" not in events:
        return title, None
    if events["push"][0]:
        raise RuntimeError(
            f"its push trigger is written inline ({events['push'][0]}), which judge_run.py does not"
            " read"
        )
    filters = mapping(events["push"][1])
    unread = sorted(set(filters) - {"branches", "paths"})
    if unread:
        raise RuntimeError(
            f"its push trigger has {', '.join(unread)}, which judge_run.py does not read"
        )
    branches = patterns(filters["branches"], "branches") if "branches" in filters else ["**"]
    paths = patterns(filters["paths"], "paths") if "paths" in filters else ["**"]
    return title, (branches, paths)


def glob_regex(pattern: str) -> re.Pattern[str]:
    parts = re.split(r"(\*\*/|\*\*|\*)", pattern)
    table = {"**/": "(?:.*/)?", "**": ".*", "*": "[^/]*"}
    return re.compile("".join(table.get(part, re.escape(part)) for part in parts) + r"\Z")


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


def watching(sha: str) -> dict[str, list[str]]:
    files = pushed_files(sha)
    found: dict[str, list[str]] = {}
    for name in run(["git", "ls-tree", "--name-only", f"{sha}:{WORKFLOWS}"]).split():
        if not name.endswith((".yml", ".yaml")):
            continue
        path = f"{WORKFLOWS}/{name}"
        try:
            title, push = push_filter(run(["git", "show", f"{sha}:{path}"]), path)
        except RuntimeError as error:
            raise RuntimeError(f"{path} at {sha[:9]}: {error}") from error
        if push is None or not any(glob_regex(pattern).match(BRANCH) for pattern in push[0]):
            continue
        matched = [
            file for file in files if any(glob_regex(pattern).match(file) for pattern in push[1])
        ]
        if matched:
            found[title] = matched
    return found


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
        "main",
        "--workflow",
        "deltahdl",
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
            own.append(f"{job['name']}: {said}")
    if not reports and not own:
        own.append(f"{job['name']}: it failed without reporting anything, so it measured nothing")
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
            found = HUNK.match(line)
            if found is None:
                raise RuntimeError(f"git diff printed {line!r}, a place judge_run.py does not read")
            start, count = int(found.group(1)), int(found.group(2) or "1")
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


def failure_details(lines: list[str]) -> list[str]:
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

    def gap_file(self, number: int, signature: str) -> str | None:
        pattern = re.compile(rf"\b{re.escape(bare_name(signature))}\s*\(")
        for path, numbers in self.added.items():
            if number not in numbers or not measured(path):
                continue
            found = enclosing_function(self.source(path), number)
            if found is None:
                if encloses(self.source(path), number, pattern):
                    return path
            elif found and re.search(rf"(?:^|::|\s){re.escape(found)}\s*[<(]", signature):
                return path
        return None

    def adds_function(self, name: str) -> bool:
        pattern = re.compile(rf"\b{re.escape(name)}\s*\(")
        return any(pattern.search("\n".join(lines)) for lines in self.text.values())


def coverage_findings(push: Push, gate: str, reports: Iterable[Report]) -> list[str]:
    findings = []
    for report in reports:
        if report.line is None:
            if push.adds_function(bare_name(report.function)):
                findings.append(f"{gate}: {report.said}")
            continue
        path = push.gap_file(report.line, report.function)
        if path:
            findings.append(f"{gate}: {report.said} [{path}]")
    return findings


@dataclass
class Endings:
    failed: list[str] = field(default_factory=list)
    coverage: list[Job] = field(default_factory=list)
    cancelled: list[str] = field(default_factory=list)
    excused: list[str] = field(default_factory=list)


class Watch:
    def __init__(self, slug: str, find_known: Callable[[], set[str]]) -> None:
        self.slug = slug
        self.find_known = find_known
        self.known: set[str] | None = None
        self.reported: set[int] = set()
        self.ended = Endings()
        self.tests: dict[str, str] = {}
        self.decider: Job | None = None

    def judge(self, run_id: int, job: Job) -> None:
        self.reported.add(job["id"])
        name = job["name"]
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
        elif name in self.known_failing():
            self.ended.excused.append(name)
            say(f"Already failing on main: {name} (failed in each of main's last {HISTORY} runs).")
        else:
            self.ended.failed.append(name)
            say(f"FAILED: {name} (job {job['id']}, run {run_id})")
            for line in failure_details(job_log(self.slug, job["id"])):
                say(f"    {line}")

    def known_failing(self) -> set[str]:
        if self.known is None:
            self.known = self.find_known()
        return self.known

    def sweep(self, runs: Iterable[Run]) -> None:
        for entry in runs:
            for job in jobs_of(self.slug, entry["databaseId"]):
                self.note(job)
                finished = job["status"] == "completed" and job["id"] not in self.reported
                if finished and (job["conclusion"] in FAILED or job["conclusion"] == "cancelled"):
                    self.judge(entry["databaseId"], job)

    def note(self, job: Job) -> None:
        if job["status"] != "completed":
            return
        if TEST_JOB.match(job["name"]) or job["name"].startswith(SCRIPT_TEST_PREFIX):
            self.tests[job["name"]] = job["conclusion"]
        elif job["name"] == SCRIPT_DECIDER:
            self.decider = job

    def script_verdicts(self) -> dict[str, str]:
        if self.decider is None or self.decider["conclusion"] != "success":
            return {}
        found = (SCRIPT_VERDICT.match(line) for line in job_log(self.slug, self.decider["id"]))
        return {SCRIPT_TEST_PREFIX + match.group(1): match.group(2) for match in found if match}

    def unpassed_tests(self) -> list[str]:
        verdicts = self.script_verdicts()
        return sorted(name for name, conclusion in self.tests.items()
                      if conclusion != "success" and name not in self.ended.failed
                      and verdicts.get(name, "untested") == "untested")

    def skipped_behind_allowed(self, unpassed: Iterable[str]) -> bool:
        return (bool(self.ended.excused or self.ended.coverage)
                and all(name in ALLOWED_TO_FAIL for name in self.ended.excused)
                and all(self.tests[name] == "skipped" for name in unpassed))


def verdict(
    sha: str, runs: Iterable[Run], watch: Watch, findings: Sequence[str], own: Sequence[str]
) -> int:
    run_ids = ", ".join(str(entry["databaseId"]) for entry in runs)
    for line in findings:
        say(f"COVERAGE GAP ON A LINE THIS PUSH ADDED: {line}")
    for line in own:
        say(f"COVERAGE TIER CHECK FAILED: {line}")
    if watch.ended.cancelled and not watch.ended.failed:
        say(
            f"VERDICT: SUPERSEDED (runs {run_ids}): a newer push cancelled"
            f" {len(watch.ended.cancelled)} job(s); judge that push's runs."
        )
        return 3
    if watch.ended.failed or findings or own:
        say(f"VERDICT: RED (runs {run_ids})")
        say(
            "Next: read each failing test's expected and actual values above, trace each through"
            " the code to the line that produced the actual value, and fix them all in a push of"
            " its own before any other work. Every issue this push meant to finish stays open."
        )
        return 1
    unpassed = watch.unpassed_tests()
    if unpassed and not watch.skipped_behind_allowed(unpassed):
        return untested(run_ids, watch, unpassed)
    if unpassed:
        allowed = [job["name"] for job in watch.ended.coverage] + watch.ended.excused
        say(f"{len(unpassed)} test job(s) were skipped behind only the jobs allowed to fail "
            f"({', '.join(allowed)}), which counts as a success.")
    say(f"VERDICT: CLEAN (runs {run_ids})")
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
        say(f"  {watch.tests[name]}: {name}")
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


def early_red(sha: str, watch: Watch) -> int:
    say(f"VERDICT: RED, EARLY ({len(watch.ended.failed)} job(s) failed while the run goes on)")
    say(
        "Next: trace each failure above now. Before pushing the fix, judge the whole run with"
        f" python3 .claude/scripts/judge_run.py --whole {sha}, and fix every failure it reports in"
        " one push of its own."
    )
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


def coverage_problems(
    slug: str, sha: str, gates: Sequence[Job], earlier: Iterable[Run]
) -> tuple[list[str], list[str]]:
    findings, own = [], []
    if gates:
        push = Push(sha, coverage_base(slug, sha, earlier))
        for job in gates:
            reports, failed_checks = gate_reports(slug, job)
            findings += coverage_findings(push, job["name"], reports)
            own += failed_checks
    return findings, own


def judge(sha: str, whole: bool) -> int:
    slug = run(["gh", "repo", "view", "--json", "nameWithOwner", "-q", ".nameWithOwner"]).strip()
    say(f"Watching the runs of {sha}.")
    expected = watching(sha)
    runs, missing = wait_for_runs(sha, expected)
    if missing:
        return no_run(sha, expected, missing)
    if not runs:
        say("No workflow watches a file this push changed, and none started within five minutes.")
        say("VERDICT: CLEAN (no run)")
        return 0
    earlier = earlier_runs(sha)
    watch = Watch(slug, lambda: preexisting(slug, earlier))
    finished = follow(sha, watch, runs, whole)
    if finished is None:
        return early_red(sha, watch)
    findings, own = coverage_problems(slug, sha, watch.ended.coverage, earlier)
    return verdict(sha, finished, watch, findings, own)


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
