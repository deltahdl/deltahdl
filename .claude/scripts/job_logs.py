import re
from collections.abc import Iterable
from dataclasses import dataclass
from typing import Any

CANCELS = "Cancel the run"
PLACE = re.compile(r"^(line |the condition at )\d+")
GAP = re.compile(
    r"##\[error\](?:line (\d+) of |the condition at (\d+):\d+ in )(.+?) "
    r"(?:is reached by no|is never (?:true|false) under)"
)
OPERATOR = re.compile(r"\boperator(?:\(\)|<=>|<<(?=[(<])|>>|->\*?|[<>]=?)")
HIDDEN = str.maketrans("<>()", "\ue000\ue001\ue002\ue003")
SHOWN = {ord(hidden): shown for shown, hidden in zip("<>()", "\ue000\ue001\ue002\ue003")}
LEFT_OUT = re.compile(r"##\[error\]the \w+ export leaves out (.+?), which")
IN_FILE = re.compile(r" \[([^\[\]\s]+)\]$")
DETAIL_LINES = 80
TEST_RUN = re.compile(r"\[ RUN      \] (\S+)")
TEST_FAILED = re.compile(r"\[  FAILED  \] (\S+?)(?:, where .+)? \(\d+ ms\)")
CTEST_FAILED = re.compile(r"^\t *((\d+) - (.+) \((?!(?:Disabled|Skipped)\))[^()]+\))")
RUNNER_FAILED = re.compile(r"^  (?:\x1b\[31m)?(?:FAIL|TIMEOUT)(?:\x1b\[0m)?: (.+)$")
COMPILER = re.compile(r"\S+\.(?:c|cc|cpp|h|hpp|py|sv):\d+(?::\d+)?: (?:fatal error|error|warning):")
TEST_BLOCK_LINES = 40
DEAD = re.compile(r"^\s*Dead: (\S+:\d+:\d+): (.+) is reached from no root$")
DEFINITION_KINDS = (
    "class template partial specialization",
    "member function template",
    "static data member",
    "conversion function",
    "function template",
    "member function",
    "class template",
    "alias template",
    "data member",
    "type alias",
    "constructor",
    "destructor",
    "enumerator",
    "enumeration",
    "function",
    "variable",
    "struct",
    "union",
    "class",
)
Job = dict[str, Any]


def as_ended(job: Job) -> Job:
    steps = job.pop("steps", [])
    failed = any(step["conclusion"] == "failure" for step in steps)
    cancelled_its_run = any(
        step["name"] == CANCELS and step["conclusion"] not in (None, "skipped") for step in steps
    )
    if failed and cancelled_its_run and job["conclusion"] == "cancelled":
        job["conclusion"] = "failure"
    return job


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


def dead_definitions(lines: Iterable[str]) -> list[tuple[str, str]]:
    found = []
    for line in lines:
        dead = DEAD.match(line)
        if not dead:
            continue
        place, told = dead.groups()
        sort = next((known for known in DEFINITION_KINDS if told.startswith(f"{known} ")), None)
        if sort is None:
            raise RuntimeError(
                f"assert-cpp-definition-is-used printed {line.strip()!r}, whose kind of definition"
                " judge_run.py does not know; add it to DEFINITION_KINDS"
            )
        found.append((told[len(sort) + 1:], f"{place}: {told} is reached from no root"))
    return found


def telling(line: str) -> bool:
    return "##[error]" in line or bool(COMPILER.search(line)) or bool(DEAD.match(line))


def failure_details(lines: list[str]) -> list[str]:
    blocks = failed_tests(lines)
    if not blocks:
        return [line for line in lines if telling(line)][:DETAIL_LINES]
    names = [f"{len(blocks)} failed test(s), every one listed:"] + [f"  {name}" for name in blocks]
    share = max(12, min(TEST_BLOCK_LINES, DETAIL_LINES // len(blocks)))
    details = []
    for block in blocks.values():
        details += block if len(block) <= share else block[:share - 1] + ["    …", block[-1]]
    return names + details[:DETAIL_LINES]


@dataclass(frozen=True)
class Report:
    said: str
    function: str
    line: int | None
    path: str | None = None

    def __str__(self) -> str:
        return self.said + (f" [{self.path}]" if self.path else "")


def split_file(said: str) -> tuple[str, str | None]:
    found = IN_FILE.search(said)
    return (said[:found.start()], found.group(1)) if found else (said, None)


def reports_in(lines: Iterable[str]) -> tuple[list[Report], list[str]]:
    reports: list[Report] = []
    own: list[str] = []
    for line in lines:
        _, marked, said = line.partition("##[error]")
        gap, left = GAP.search(line), LEFT_OUT.search(line)
        if gap:
            told, path = split_file(said)
            reports.append(Report(told, gap.group(3), int(gap.group(1) or gap.group(2)), path))
        elif left:
            told, path = split_file(said)
            reports.append(Report(told, left.group(1), None, path))
        elif marked and not said.startswith("Process completed with exit code"):
            own.append(said)
    if not reports and not own:
        own.append("it failed without reporting anything, so it measured nothing")
    return reports, own


def function_name(signature: str) -> str:
    text = re.sub(r"\[abi:\w+\]|\(anonymous namespace\)::", "", signature)
    text = OPERATOR.sub(lambda found: found.group().translate(HIDDEN), text)
    while (outer := re.sub(r"<[^<>]*>", "", text)) != text:
        text = outer
    return re.sub(r"^.* (?<!operator )", "", text.split("(", 1)[0]).translate(SHOWN)


def bare_name(signature: str) -> str:
    return function_name(signature).split("::")[-1]


@dataclass(frozen=True)
class Failure:
    workflow: str
    job: str
    name: str
    said: str
    charged: str
    excused: bool = False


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


def kind(report: Report | Gap) -> str:
    return PLACE.sub(r"\1", report.said.replace(report.function, "", 1))


def found_failures(
    workflow: str, job: str, lines: list[str], sha: str, excused: bool = False
) -> list[Failure]:
    tests = [
        Failure(workflow, job, test, f"the test failed in {job}", sha, excused)
        for test in failed_tests(lines)
    ]
    dead = [
        Failure(workflow, job, name, said, sha, excused) for name, said in dead_definitions(lines)
    ]
    whole = Failure(workflow, job, job, f"the job failed in {workflow}", sha, excused)
    return tests or dead or [whole]
