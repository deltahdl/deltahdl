import re
import sys
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
from xml.etree import ElementTree

from lib.python.run_tests_common import BINARY, REPO_ROOT

FILE_SYSTEM_CALLS = (
    "open", "openat", "openat2", "creat", "mkdir", "mkdirat", "unlink",
    "unlinkat", "rmdir", "rename", "renameat", "renameat2", "link", "linkat",
    "symlink", "symlinkat", "chmod", "fchmodat", "truncate", "getdents64",
    "stat", "lstat", "newfstatat", "statx", "access", "faccessat",
    "faccessat2", "readlink", "readlinkat", "chdir",
)
PROGRAM_CALLS = ("execve", "execveat")
SOCKET_CALLS = ("socket", "connect", "bind")
OUTSIDE_CALLS = FILE_SYSTEM_CALLS + PROGRAM_CALLS + SOCKET_CALLS
DESCRIPTOR_STAT_CALLS = ("newfstatat", "statx")

_CALL_RE = re.compile(r"^\d+\s+(?P<name>[a-z0-9_]+)\((?P<args>.*)$")
_MARKER_RE = re.compile(r'^-1, "deltahdl-case-(?P<event>start|end) (?P<case>[^"\\]+)\\n"')
_RUN_RE = re.compile(r"\[ RUN      \] (?P<case>[^\\\" ]+)\\n")
_PATH_RE = re.compile(r'"((?:[^"\\]|\\.)*)"')
_DESCRIPTOR_STAT_RE = re.compile(r'^\d+, "", ')
_LIBRARY_RE = re.compile(r"\.so(\.[0-9]+)*$")
_PRELOAD_ENTRY = '"LD_PRELOAD='
PROGRAM = BINARY.relative_to(REPO_ROOT)


@dataclass(frozen=True)
class OutsideCall:
    case: str
    call: str
    args: str


@dataclass(frozen=True)
class Trace:
    cases: tuple[str, ...]
    ran: tuple[str, ...]
    calls: tuple[OutsideCall, ...]


def strace_filter() -> str:
    return ",".join(("write",) + OUTSIDE_CALLS)


def asks_about_a_descriptor(name: str, args: str) -> bool:
    return (
        name in DESCRIPTOR_STAT_CALLS
        and _DESCRIPTOR_STAT_RE.match(args) is not None
        and "AT_EMPTY_PATH" in args
    )


def first_path(args: str) -> str:
    match = _PATH_RE.search(args)
    return match.group(1) if match else ""


def read_trace(lines: Iterable[str]) -> Trace:
    cases: list[str] = []
    ran: list[str] = []
    calls: list[OutsideCall] = []
    current = ""
    for line in lines:
        match = _CALL_RE.match(line.rstrip("\n"))
        if match is None:
            continue
        name, args = match.group("name"), match.group("args")
        marker = _MARKER_RE.match(args) if name == "write" else None
        if marker is not None:
            case = marker.group("case")
            if marker.group("event") == "end":
                current = "" if case == current else current
            elif not current:
                current = case
                cases.append(case)
        elif name == "write":
            ran.extend(m.group("case") for m in _RUN_RE.finditer(args))
        elif current and not asks_about_a_descriptor(name, args):
            calls.append(OutsideCall(current, name, args))
    return Trace(tuple(cases), tuple(ran), tuple(calls))


def unmarked_cases(trace: Trace) -> list[str]:
    return [case for case in trace.ran if case not in trace.cases]


def cases_run(junit_xml: str) -> int:
    return sum(
        case.find("skipped") is None
        for case in ElementTree.fromstring(junit_xml).iter("testcase")
    )


def count_findings(trace: Trace, ran: int) -> list[str]:
    if ran and len(trace.cases) == ran:
        return []
    return [f"pytest ran {ran} cases, but the trace marks {len(trace.cases)}"]


def read_report(path: str) -> str:
    return Path(path).read_text(encoding="utf-8")


def unit_findings(trace: Trace) -> list[str]:
    return [
        f"{call.case} calls {call.call}({call.args}"
        for call in trace.calls
    ]


def integration_findings(trace: Trace) -> list[str]:
    reaching = {call.case for call in trace.calls}
    return [
        f"{case} uses nothing outside its process"
        for case in trace.cases
        if case not in reaching
    ]


def starts_the_program(call: OutsideCall) -> bool:
    return call.call in PROGRAM_CALLS and first_path(call.args) == str(BINARY)


def e2e_findings(trace: Trace) -> list[str]:
    starts = [call for call in trace.calls if starts_the_program(call)]
    started = {call.case for call in starts}
    findings = [
        f"{case} starts no {PROGRAM}"
        for case in trace.cases
        if case not in started
    ] + [
        f"{call.case} starts {PROGRAM} with LD_PRELOAD set"
        for call in starts
        if _PRELOAD_ENTRY in call.args
    ]
    if not trace.cases:
        findings.append("the trace shows no case")
    return findings


def proof_findings(trace: Trace) -> list[str]:
    names = {call.call for call in trace.calls}
    wanted: dict[str, bool] = {
        "file opened": bool(names & set(FILE_SYSTEM_CALLS)),
        "program started": bool(names & set(PROGRAM_CALLS)),
        "shared library loaded": any(
            call.call in FILE_SYSTEM_CALLS
            and _LIBRARY_RE.search(first_path(call.args)) is not None
            for call in trace.calls
        ),
        "socket opened": bool(names & set(SOCKET_CALLS)),
    }
    return [
        f"the trace shows no {what}" for what, seen in wanted.items() if not seen
    ]


TIER_FINDINGS = {
    "unit": unit_findings,
    "integration": integration_findings,
    "e2e": e2e_findings,
    "proof": proof_findings,
}


def main() -> int:
    argv = sys.argv[1:]
    if argv == ["filter"]:
        print(strace_filter())
        return 0
    if len(argv) not in (2, 3) or argv[0] not in TIER_FINDINGS:
        print("usage: assert_tests_are_in_their_tier filter | "
              "(unit | integration | e2e | proof) <test source> "
              "[<pytest's JUnit report>] < <strace output>")
        return 2
    tier, source, *reports = argv
    trace = read_trace(sys.stdin)
    findings = [
        f"{case} ran without a case marker" for case in unmarked_cases(trace)
    ] + [
        finding for report in reports
        for finding in count_findings(trace, cases_run(read_report(report)))
    ] + TIER_FINDINGS[tier](trace)
    for finding in findings:
        print(f"::error file={source}::{finding}")
    print(f"{source}: {len(trace.cases)} cases traced, "
          f"{len(trace.calls)} calls outside the process, "
          f"{len(findings)} findings")
    return 1 if findings else 0
