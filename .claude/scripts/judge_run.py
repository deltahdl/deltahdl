import argparse
import json
import re
import subprocess
import sys
import time

POLL_SECONDS = 60
FIRST_RUN_SECONDS = 300
HISTORY = 5
RETRIES = 4
JOB_PAGES = (100, 50, 25, 5, 1)
DETAIL_LINES = 80
FAILED = {"failure", "timed_out", "startup_failure", "action_required"}
TIERS = ("assert-coverage-unit-tests", "assert-coverage-integration-tests", "assert-coverage-e2e-tests")
TEST_JOB = re.compile(r"^(?:run-)?(?:supplemental-e2e-tests?|unit-tests?|integration-tests?|sv-tests)(?:-|$)")
SCRIPT_TEST_PREFIX = "test-"
SCRIPT_DECIDER = "determine-which-script-tests-to-run"
SCRIPT_VERDICT = re.compile(r"^([a-z0-9-]+)=(untested|passed)$")
STAMP = re.compile(r"^\S+Z ")
GAP = re.compile(
    r"##\[error\](?:line (\d+) of |the condition at (\d+):\d+ in )(.+?) "
    r"(?:is reached by no|is never (?:true|false) under)"
)
LEFT_OUT = re.compile(r"##\[error\]the \w+ export leaves out (.+?), which")
TEST_RUN = re.compile(r"\[ RUN      \] (\S+)")
TEST_FAILED = re.compile(r"\[  FAILED  \] (\S+) \(\d+ ms\)")
HEADER = re.compile(
    r"^\s*(?!(?:return|else|case|throw|delete|new|goto|co_return)\b)"
    r"[\w:<>*&,\s]*?[\w>*&]\s+[*&]?([~\w:]+)\s*\("
)
NOT_FUNCTIONS = {"if", "for", "while", "switch", "catch", "sizeof", "alignof", "decltype", "static_assert"}
COMPILER = re.compile(r"\S+\.(?:c|cc|cpp|h|hpp|py|sv):\d+(?::\d+)?: (?:fatal error|error|warning):")
TEST_BLOCK_LINES = 40
HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")


def say(text):
    print(text, flush=True)


def run(arguments, check=True):
    for attempt in range(RETRIES):
        result = subprocess.run(arguments, capture_output=True, text=True, errors="replace", check=False)
        if result.returncode == 0 or not check:
            return result.stdout
        if attempt + 1 < RETRIES:
            time.sleep(15)
    raise RuntimeError(f"{' '.join(arguments[:4])} failed: {result.stderr.strip()[:300]}")


def gh_json(arguments):
    return json.loads(run(["gh", *arguments]) or "null")


def attempt(arguments):
    result = subprocess.run(arguments, capture_output=True, text=True, errors="replace", check=False)
    return result.stdout if result.returncode == 0 else None


def jobs_of(slug, run_id):
    jobs, sizes = [], list(JOB_PAGES)
    while True:
        size = sizes[0]
        arguments = ["gh", "api", f"repos/{slug}/actions/runs/{run_id}/jobs?per_page={size}&page={len(jobs) // size + 1}",
                     "--jq", "[.jobs[] | {id, name, status, conclusion}]"]
        listing = run(arguments) if len(sizes) == 1 else attempt(arguments)
        if listing is None:
            sizes.pop(0)
            say(f"GitHub refused a page of {size} jobs of run {run_id}; asking for {sizes[0]} at a time.")
            continue
        page = json.loads(listing or "null") or []
        jobs.extend(page)
        if len(page) < size:
            return jobs


def job_log(slug, job_id):
    token = run(["gh", "auth", "token"]).strip()
    text = run(["curl", "-sL", "-H", f"Authorization: Bearer {token}",
                f"https://api.github.com/repos/{slug}/actions/jobs/{job_id}/logs"], check=False)
    return [STAMP.sub("", line) for line in text.splitlines()]


def runs_of(sha):
    return gh_json(["run", "list", "--commit", sha, "--limit", "50",
                    "--json", "databaseId,workflowName,status,conclusion"]) or []


def wait_for_runs(sha):
    waited = 0
    while waited <= FIRST_RUN_SECONDS:
        runs = runs_of(sha)
        if runs:
            return runs
        time.sleep(20)
        waited += 20
    return []


def is_ancestor(older, newer):
    return subprocess.run(["git", "merge-base", "--is-ancestor", older, newer], capture_output=True, check=False).returncode == 0


def earlier_runs(sha):
    runs = gh_json(["run", "list", "--branch", "main", "--workflow", "deltahdl", "--status", "completed",
                    "--limit", "40", "--json", "databaseId,headSha,conclusion"]) or []
    return [entry for entry in runs if entry["headSha"] != sha and entry["conclusion"] in ("success", "failure")
            and is_ancestor(entry["headSha"], sha)]


def finished_jobs(slug, run_id, cache={}):
    if run_id not in cache:
        cache[run_id] = jobs_of(slug, run_id)
    return cache[run_id]


def preexisting(slug, earlier):
    if len(earlier) < HISTORY:
        return set()
    failing, failed_once = None, set()
    for entry in earlier[:HISTORY]:
        jobs = finished_jobs(slug, entry["databaseId"])
        failed = {job["name"] for job in jobs if job["conclusion"] in FAILED}
        skipped = {job["name"] for job in jobs if job["conclusion"] == "skipped"}
        failed_once |= failed
        names = failed | skipped
        failing = names if failing is None else failing & names
    return (failing or set()) & failed_once


def coverage_base(slug, sha, earlier):
    for entry in earlier:
        jobs = finished_jobs(slug, entry["databaseId"])
        if not any(job["name"] in TIERS and job["conclusion"] == "skipped" for job in jobs):
            return entry["headSha"]
    return f"{sha}~1"


def added_lines(base, sha):
    diff = run(["git", "diff", "-U0", base, sha], check=False)
    added, text, path = {}, {}, None
    for line in diff.splitlines():
        if line.startswith("+++ "):
            path = line[6:] if line.startswith("+++ b/") else None
            if path:
                added.setdefault(path, set())
                text.setdefault(path, [])
        elif path and line.startswith("@@"):
            found = HUNK.match(line)
            start, count = int(found.group(1)), int(found.group(2) or "1")
            added[path].update(range(start, start + count))
        elif path and line.startswith("+"):
            text[path].append(line[1:])
    return added, text


def bare_name(signature):
    cleaned = re.sub(r"\[abi:\w+\]", "", signature.replace("(anonymous namespace)", "anonymous"))
    return cleaned.split("(", 1)[0].split("::")[-1].strip()


def failure_details(lines):
    blocks, started = {}, {}
    for index, line in enumerate(lines):
        began = TEST_RUN.search(line)
        if began:
            started[began.group(1)] = index
            continue
        failed = TEST_FAILED.search(line)
        if failed and failed.group(1) in started:
            blocks[failed.group(1)] = lines[started.pop(failed.group(1)):index + 1]
    if not blocks:
        return [line for line in lines if "##[error]" in line or COMPILER.search(line)][:DETAIL_LINES]
    names = [f"{len(blocks)} failed test(s), every one listed:"] + [f"  {name}" for name in blocks]
    share = max(12, min(TEST_BLOCK_LINES, DETAIL_LINES // len(blocks)))
    details = []
    for block in blocks.values():
        details += block if len(block) <= share else block[:share - 1] + ["    …", block[-1]]
    return names + details[:DETAIL_LINES]


TYPE_BODY = re.compile(r"^\s*(?:template\s*<.*>\s*)?(?:class|struct|union|enum)\b[^;(]*$")


def header_name(line):
    found = HEADER.match(line)
    if not found or line.rstrip().endswith(";"):
        return None
    name = found.group(1).split("::")[-1]
    return None if name in NOT_FUNCTIONS else name


def enclosing_function(source, number):
    lines = source.splitlines()
    target = min(number, len(lines)) - 1
    while target >= 0 and not lines[target].strip():
        target -= 1
    if target < 0:
        return None
    own = header_name(lines[target])
    if own:
        return own
    depth = len(lines[target]) - len(lines[target].lstrip())
    if lines[target].strip().startswith("}"):
        depth += 1
    for line in reversed(lines[:target]):
        stripped = line.strip()
        if not stripped or stripped.startswith(("//", "#", "}")):
            continue
        indent = len(line) - len(line.lstrip())
        if indent >= depth:
            continue
        depth = indent
        if TYPE_BODY.match(line):
            return ""
        name = header_name(line)
        if name:
            return name
        if indent == 0:
            return None
    return None


def encloses(source, number, pattern):
    lines = source.splitlines()
    for line in reversed(lines[:number]):
        if not line or line[0].isspace() or line[0] in "}#/":
            continue
        if line.startswith(("class ", "struct ", "namespace", "template")):
            return bool(pattern.search(source))
        if "(" in line:
            return bool(pattern.search(line))
    return bool(pattern.search(source))


class Push:
    def __init__(self, sha, base):
        self.sha = sha
        self.added, self.text = added_lines(base, sha)
        self.sources = {}

    def source(self, path):
        if path not in self.sources:
            self.sources[path] = run(["git", "show", f"{self.sha}:{path}"], check=False)
        return self.sources[path]

    def gap_file(self, number, signature):
        pattern = re.compile(rf"\b{re.escape(bare_name(signature))}\s*\(")
        for path, numbers in self.added.items():
            if number not in numbers:
                continue
            found = enclosing_function(self.source(path), number)
            if found is None:
                if encloses(self.source(path), number, pattern):
                    return path
            elif found and re.search(rf"(?:^|::|\s){re.escape(found)}\s*[<(]", signature):
                return path
        return None

    def adds_function(self, name):
        pattern = re.compile(rf"\b{re.escape(name)}\s*\(")
        return any(pattern.search("\n".join(lines)) for lines in self.text.values())


def coverage_findings(slug, push, job):
    findings, own = [], []
    for line in job_log(slug, job["id"]):
        if "##[error]" not in line:
            continue
        message = line.split("##[error]", 1)[1]
        gap, left = GAP.search(line), LEFT_OUT.search(line)
        if gap:
            path = push.gap_file(int(gap.group(1) or gap.group(2)), gap.group(3))
            if path:
                findings.append(f"{job['name']}: {message} [{path}]")
        elif left:
            if push.adds_function(bare_name(left.group(1))):
                findings.append(f"{job['name']}: {message}")
        elif job["name"] in TIERS and not message.startswith("Process completed with exit code"):
            own.append(f"{job['name']}: {message}")
    return findings, own


class Watch:
    def __init__(self, slug, find_known):
        self.slug = slug
        self.find_known = find_known
        self.known = None
        self.reported = set()
        self.failed = []
        self.coverage = []
        self.cancelled = []
        self.excused = []
        self.tests = {}
        self.decider = None

    def judge(self, run_id, job):
        self.reported.add(job["id"])
        name = job["name"]
        if job["conclusion"] == "cancelled":
            self.cancelled.append(name)
        elif name.startswith("assert-coverage"):
            self.coverage.append(job)
            say(f"Coverage gate failed: {name}; judged against the lines this push added once the run ends.")
        elif name in self.known_failing():
            self.excused.append(name)
            say(f"Already failing on main: {name} (failed in each of main's last {HISTORY} runs).")
        else:
            self.failed.append(name)
            say(f"FAILED: {name} (job {job['id']}, run {run_id})")
            for line in failure_details(job_log(self.slug, job["id"])):
                say(f"    {line}")

    def known_failing(self):
        if self.known is None:
            self.known = self.find_known()
        return self.known

    def sweep(self, runs):
        for entry in runs:
            for job in jobs_of(self.slug, entry["databaseId"]):
                self.note(job)
                finished = job["status"] == "completed" and job["id"] not in self.reported
                if finished and (job["conclusion"] in FAILED or job["conclusion"] == "cancelled"):
                    self.judge(entry["databaseId"], job)

    def note(self, job):
        if job["status"] != "completed":
            return
        if TEST_JOB.match(job["name"]) or job["name"].startswith(SCRIPT_TEST_PREFIX):
            self.tests[job["name"]] = job["conclusion"]
        elif job["name"] == SCRIPT_DECIDER:
            self.decider = job

    def script_verdicts(self):
        if self.decider is None or self.decider["conclusion"] != "success":
            return {}
        found = (SCRIPT_VERDICT.match(line) for line in job_log(self.slug, self.decider["id"]))
        return {SCRIPT_TEST_PREFIX + match.group(1): match.group(2) for match in found if match}

    def unpassed_tests(self):
        verdicts = self.script_verdicts()
        return sorted(name for name, conclusion in self.tests.items()
                      if conclusion != "success" and name not in self.failed
                      and verdicts.get(name, "untested") == "untested")


def verdict(sha, runs, watch, findings, own):
    run_ids = ", ".join(str(entry["databaseId"]) for entry in runs)
    for line in findings:
        say(f"COVERAGE GAP ON A LINE THIS PUSH ADDED: {line}")
    for line in own:
        say(f"COVERAGE TIER CHECK FAILED: {line}")
    if watch.cancelled and not watch.failed:
        say(f"VERDICT: SUPERSEDED (runs {run_ids}): a newer push cancelled {len(watch.cancelled)} job(s); judge that push's runs.")
        return 3
    if watch.failed or findings or own:
        say(f"VERDICT: RED (runs {run_ids})")
        say("Next: read each failing test's expected and actual values above, trace each through the code to the line "
            "that produced the actual value, and fix them all in a push of its own before any other work. Every issue "
            "this push meant to finish stays open.")
        return 1
    unpassed = watch.unpassed_tests()
    if unpassed:
        return untested(run_ids, watch, unpassed)
    say(f"VERDICT: CLEAN (runs {run_ids})")
    say(f"Next, for each issue this push finished: check that every test it lists is in the tree at {sha} under its "
        "plain name; rewrite its body, ticking each case and saying what the fix did; close it with gh issue close N "
        f"--reason completed --comment naming each commit and run {run_ids}; read the state back with gh issue view N "
        "--json state.")
    return 0


def untested(run_ids, watch, unpassed):
    excused = watch.excused + [job["name"] for job in watch.coverage]
    say(f"{len(unpassed)} test job(s) did not pass, every one listed:")
    for name in unpassed:
        say(f"  {watch.tests[name]}: {name}")
    say(f"Excused failures they waited behind: {', '.join(excused) or 'none'}")
    say(f"VERDICT: TESTS DID NOT PASS (runs {run_ids})")
    say("Next: close no issue on this run. Every issue this push meant to finish stays open until a run whose test "
        "jobs all pass. Make the excused failures above pass where the code can; where one is a gate the user is "
        "deciding about, report it to the user and leave the issues open.")
    return 4


def early_red(sha, watch):
    say(f"VERDICT: RED, EARLY ({len(watch.failed)} job(s) failed while the run goes on)")
    say("Next: trace each failure above now. Before pushing the fix, judge the whole run with "
        f"python3 .claude/scripts/judge_run.py --whole {sha}, and fix every failure it reports in one push of its own.")
    return 1


def main():
    parser = argparse.ArgumentParser(prog="judge_run.py")
    parser.add_argument("sha", nargs="?")
    parser.add_argument("--whole", action="store_true")
    args = parser.parse_args()
    sha = args.sha or run(["git", "rev-parse", "HEAD"]).strip()
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        say(f"ERROR: {sha!r} is not a full 40-character SHA; pass \"$(git rev-parse HEAD)\".")
        return 2
    slug = run(["gh", "repo", "view", "--json", "nameWithOwner", "-q", ".nameWithOwner"]).strip()
    say(f"Watching the runs of {sha}.")
    runs = wait_for_runs(sha)
    if not runs:
        say("No workflow started within five minutes: the push touched no path a workflow watches.")
        say("VERDICT: CLEAN (no run)")
        return 0
    earlier = earlier_runs(sha)
    watch = Watch(slug, lambda: preexisting(slug, earlier))
    while True:
        runs = runs_of(sha)
        watch.sweep(runs)
        if all(entry["status"] == "completed" for entry in runs):
            break
        if watch.failed and not args.whole:
            return early_red(sha, watch)
        time.sleep(POLL_SECONDS)
    findings, own = [], []
    push = Push(sha, coverage_base(slug, sha, earlier)) if watch.coverage else None
    for job in watch.coverage:
        found, failed_checks = coverage_findings(slug, push, job)
        findings += found
        own += failed_checks
    return verdict(sha, runs, watch, findings, own)


if __name__ == "__main__":
    sys.exit(main())
