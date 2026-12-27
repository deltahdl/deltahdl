import re
from collections.abc import Iterable
from pathlib import Path

import red_runs
import rules
import started_issues

KINDS = frozenset({".sv", ".svh", ".v", ".vh"})
MARK = re.compile(r"^// Shown by (\w+\.\w+)(?:, left to #(\d+))?$", re.MULTILINE)
WRITTEN = r"^ *TEST(_[FP])?\("
TEST = re.compile(r"TEST(?:_[FP])?\(\s*(\w+),\s*(\w+)\)")
DISABLED = "DISABLED_"
NO_SCRATCH = (
    "  This event names no scratchpad, so whether a design tried by hand is left out of the tests"
    " is unknown."
)
UNSHOWN = (
    "  These designs in {scratch} are in no test of the pushed tree: {names}. A design tried by"
    " hand is a case like any other: take its outcome from the clause, search test/ for a test that"
    " shows it, and write one where none does. Then name each such test in the design, in a line of"
    " its own: '// Shown by Suite.Name', or, where deltahdl gets the case wrong, '// Shown by"
    " Suite.DISABLED_Name, left to #N', with the open issue whose body lists that test. Delete a"
    " design only when it is no case: one that is broken, or that repeats another."
)


def designs(scratch: Path) -> dict[str, list[tuple[str, str]]]:
    return {
        str(path.relative_to(scratch)): MARK.findall(
            path.read_text(encoding="utf-8", errors="replace")
        )
        for path in sorted(scratch.rglob("*"))
        if path.suffix in KINDS and path.is_file()
    }


def written(root: Path, tips: Iterable[str]) -> set[str]:
    asked = ("grep", "-h", "-A1", "-E", WRITTEN, *tips, "--", "test/")
    found = TEST.findall(rules.run_git(root, asked, (0, 1)).stdout)
    return {f"{suite}.{name}" for suite, name in found}


def bodies(root: Path, numbers: set[str]) -> dict[str, str]:
    told = started_issues.answers(root, sorted(numbers), "state body") if numbers else {}
    return {
        number: answer["body"]
        for number, answer in told.items()
        if answer is not None and answer["state"] == started_issues.OPEN
    }


def missing(root: Path, tips: Iterable[str], scratch: Path | None) -> list[str]:
    if scratch is None:
        return [NO_SCRATCH]
    marked = designs(scratch)
    if not marked:
        return []
    there = written(root, tips)
    left_to = bodies(root, {number for marks in marked.values() for _, number in marks if number})

    def holds(test: str, number: str) -> bool:
        listed = re.search(rf"\b{test}\b", left_to.get(number, "")) is not None
        return test in there and (listed or DISABLED not in test)

    names = [
        name
        for name, marks in marked.items()
        if not marks or not all(holds(test, number) for test, number in marks)
    ]
    return [UNSHOWN.format(scratch=scratch, names=red_runs.told_short(names))] if names else []
