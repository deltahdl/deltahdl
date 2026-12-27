import re
from collections.abc import Iterable, Mapping
from pathlib import Path

import design_readings
import red_runs
import rules
import started_issues

KINDS = frozenset({".sv", ".svh", ".v", ".vh"})
MARK = re.compile(r"^// Shown by (\w+\.\w+)(?:, left to #(\d+))?$", re.MULTILINE)
LEFT_OPEN = re.compile(r"^// Left open to #(\d+)$", re.MULTILINE)
WRITTEN = r"^ *TEST(_[FP])?\("
TEST = re.compile(r"TEST(?:_[FP])?\(\s*(\w+),\s*(\w+)\)")
DISABLED = "DISABLED_"
FIELDS = f"state body {started_issues.LABELS}"
NO_SCRATCH = (
    "  This event names no scratchpad, so whether a design tried by hand is left out of the tests"
    " is unknown."
)
UNREAD = (
    "  These designs in {scratch} have no outcome that two readings of the standard agree on:"
    " {names}. Work out from the clauses, before looking at what deltahdl does, what they require,"
    " and write it in the design in one line: '// Requires: ' and then prints \"the text\","
    " errors at 3, 5+7 (the line of each error, joined where lines break a rule only together),"
    " accepted, or open where the standard does not settle it. Pass"
    " the designs to python3 .claude/hooks/design_readings.py hand --scratch {scratch}, and start"
    " an lrm-reader agent whose prompt is the paths that prints and nothing else. Where the reader"
    " differs, read the clauses again. An outcome counts once a new reader has agreed with it"
    " since it was last changed and more readers agree with it than differ."
)
UNSHOWN = (
    "  These designs in {scratch} are in no test of the pushed tree: {names}. Search test/ for a"
    " test that shows the outcome both readings gave, and write one where none does. Then name"
    " each such test in the design, in a line of its own: '// Shown by Suite.Name', or, where"
    " deltahdl gets the case wrong, '// Shown by Suite.DISABLED_Name, left to #N', with the open"
    " issue whose body lists that test. A design whose outcome is open gets no test: it says"
    f" '// Left open to #N', with the open issue labelled '{rules.DECISION_LABEL}' that asks the"
    " question. Delete a design only when it is no case: one that is broken, that repeats another,"
    " or that turns on what the standard leaves to the implementation."
)


def designs(scratch: Path) -> dict[str, str]:
    handed = design_readings.folder(scratch)
    return {
        str(path.relative_to(scratch)): design_readings.text_of(path)
        for path in sorted(scratch.rglob("*"))
        if path.suffix in KINDS and path.is_file() and not path.is_relative_to(handed)
    }


def written(root: Path, tips: Iterable[str]) -> set[str]:
    asked = ("grep", "-h", "-A1", "-E", WRITTEN, *tips, "--", "test/")
    found = TEST.findall(rules.run_git(root, asked, (0, 1)).stdout)
    return {f"{suite}.{name}" for suite, name in found}


def open_issues(root: Path, texts: Iterable[str]) -> dict[str, started_issues.Answer]:
    asked = {
        number
        for text in texts
        for number in (*LEFT_OPEN.findall(text), *(left_to for _, left_to in MARK.findall(text)))
        if number
    }
    told = started_issues.answers(root, sorted(asked), FIELDS) if asked else {}
    return {
        number: answer
        for number, answer in told.items()
        if answer is not None and answer["state"] == started_issues.OPEN
    }


def is_shown(text: str, there: set[str], issues: Mapping[str, started_issues.Answer]) -> bool:
    marks = MARK.findall(text)
    listed = {
        test
        for test, number in marks
        if number in issues and re.search(rf"\b{test}\b", issues[number]["body"])
    }
    return bool(marks) and all(
        test in there and (test in listed or DISABLED not in test) for test, _ in marks
    )


def is_left_open(text: str, issues: Mapping[str, started_issues.Answer]) -> bool:
    numbers = LEFT_OPEN.findall(text)
    return bool(numbers) and all(
        number in issues and started_issues.for_a_person(issues[number], frozenset())
        for number in numbers
    )


def missing(root: Path, tips: Iterable[str], scratch: Path | None) -> list[str]:
    if scratch is None:
        return [NO_SCRATCH]
    texts = designs(scratch)
    if not texts:
        return []
    told = design_readings.entries(scratch)
    there, issues = written(root, tips), open_issues(root, texts.values())
    unread, unshown = list[str](), list[str]()
    for name, text in texts.items():
        outcome = design_readings.agreed(told.get(design_readings.key_of(text), []), text)
        if outcome is None:
            unread.append(name)
        elif outcome == design_readings.OPEN:
            unshown += [] if is_left_open(text, issues) else [name]
        else:
            unshown += [] if is_shown(text, there, issues) else [name]
    return [
        said.format(scratch=scratch, names=red_runs.told_short(names))
        for said, names in ((UNREAD, unread), (UNSHOWN, unshown))
        if names
    ]
