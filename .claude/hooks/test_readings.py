import fnmatch
import json
import re
from collections.abc import Iterable, Mapping
from pathlib import Path
from typing import NamedTuple

import citations
import design_readings
import design_tests
import red_runs
import rules

SOURCES = (".cpp", ".h")
CODE = "src"
LITERAL = re.compile(
    r'\b(?:u8|[uUL])?R"(?P<mark>[^\s()\\"]*)\((?P<raw>.*?)\)(?P=mark)"'
    r"|(?<!\w)'(?P<char>(?:[^'\\\n]|\\.)+)'"
    r'|"(?P<plain>(?:[^"\\\n]|\\.)*)"',
    re.DOTALL,
)
JOINED = re.compile(r'"\d+"(?:\s*"\d+")*')
ESCAPED = re.compile(r"\\(.)")
ESCAPES = {"n": "\n", "t": "\t"}
CHUNK = re.compile(r"^[\w\[].*\n?(?:^(?![\w\[]|\}  //).*\n?)*", re.MULTILINE)
NAME = re.compile(r"(\w+)\s*(?:\[[^\]]*\]\s*)*(?:[=({;]|:(?!:))")
WORD = re.compile(r"[A-Za-z_]\w*")
WHOLE = re.compile(
    r"[\w`(].*\bend(?:module|package|interface|program|class|primitive|checker|config)\b"
    r"(?:\s*:\s*\w+)?",
    re.DOTALL,
)
CALLS_C = re.compile(r"vpi_\w+\(|svdpi|RunModuleWithC")
EXCUSED = re.compile(r"^No design: (\S+): \S.*$", re.MULTILINE)
READING = (
    " Write the design of each into a file of its own in {scratch}, with what the clauses require"
    " of it, and have an lrm-reader agent read it, as .claude/hooks/design_tests.py says of a"
    " design tried by hand. A design whose test looks at a variable displays that variable. Then"
    " name the test in it: '// Shown by Suite.Name'."
)
FEWER = (
    "  These tests, which this push adds or changes, hold more designs than two readings of the"
    " standard agree on: {names}." + READING + " A test that holds no design of its own, whose"
    " design was there before with the same outcome, or that looks at what a C program is told, is"
    " excused by a line of the commit's message: 'No design: Suite.Name: ' and the reason, with *"
    " for a part of the name."
)
OTHERWISE = (
    "  These tests do not hold the text that both readings say their design prints: {names}. Read"
    " the clauses again, and mend the test or the reading, whichever they show to be wrong."
)
NO_TEST = (
    "  This push changes what deltahdl does, and adds or changes no test: {names}. Show the change"
    " in a test." + READING + " A change that leaves the outcome of every design as it was says so"
    f" in a line of its message: 'No design: {CODE}: ' and the reason."
)


class Held(NamedTuple):
    text: str
    said: frozenset[str]

    def designs(self) -> frozenset[str]:
        return frozenset(
            " ".join(each.split()) for each in self.said if WHOLE.fullmatch(each.strip())
        )

    def prints(self, printed: str) -> bool:
        return any(printed in trimmed(each) for each in self.said)


class Changed(NamedTuple):
    tests: dict[str, Held]
    before: set[str]
    code: list[str]
    excused: list[str]


def trimmed(text: str) -> str:
    return "\n".join(line.rstrip() for line in text.rstrip().split("\n"))


def meant(literal: re.Match[str]) -> str:
    if literal["raw"] is not None:
        return literal["raw"]
    return ESCAPED.sub(lambda found: ESCAPES.get(found[1], found[1]), literal["plain"])


def masked(text: str) -> tuple[str, list[str]]:
    kept, joined = list[str](), list[str]()

    def keep(literal: re.Match[str]) -> str:
        if literal["char"] is not None:
            return f"'{'_'.join(str(ord(each)) for each in literal['char'])}'"
        kept.append(meant(literal))
        return f'"{len(kept) - 1}"'

    def join(found: re.Match[str]) -> str:
        joined.append("".join(kept[int(each)] for each in re.findall(r"\d+", found[0])))
        return f'"{len(joined) - 1}"'

    return JOINED.sub(join, LITERAL.sub(keep, text)), joined


def reached(chunk: str, named: Mapping[str, str]) -> list[str]:
    seen, left = dict[str, str](), [chunk]
    while left:
        words = set(WORD.findall(left.pop()))
        fresh = {name: named[name] for name in words & named.keys() - seen.keys()}
        seen |= fresh
        left += fresh.values()
    return [chunk, *(seen[name] for name in sorted(seen))]


def tests_of(text: str) -> dict[str, Held]:
    plain, joined = masked(text)
    tests, named, always = dict[str, str](), dict[str, str](), list[str]()
    for chunk in CHUNK.findall(plain):
        test, name = design_tests.TEST.match(chunk), NAME.search(chunk)
        if test is not None:
            tests[".".join(test.groups())] = chunk
        elif name is not None:
            named[name[1]] = named.get(name[1], "") + chunk
        else:
            always.append(chunk)
    found = dict[str, Held]()
    for test_name, chunk in tests.items():
        body = chunk[chunk.index(")"):]
        whole = "".join("".join([*reached(body, named), *always]).split())
        said = frozenset(joined[int(each)] for each in re.findall(r'"(\d+)"', whole))
        filled = re.sub(r'"(\d+)"', lambda at: json.dumps(joined[int(at[1])]), whole)
        found[test_name] = Held(filled, said)
    return found


def tests_at(root: Path, revision: str, names: Iterable[str]) -> dict[str, Held]:
    there = rules.git_names(root, "ls-tree", "-r", "--name-only", revision, "--", *names)
    return {
        test: held
        for name in there
        for test, held in tests_of(rules.git(root, "show", f"{revision}:{name}")).items()
    }


def is_off(test: str) -> bool:
    return design_tests.DISABLED in test


def compared(root: Path, commit: str, names: list[str], push: Changed) -> None:
    before, after = (tests_at(root, at, names) for at in (f"{commit}^", commit))
    known = {(held.text, is_off(test)) for test, held in before.items()}
    push.before.update(*(held.designs() for held in before.values()))
    for test, held in after.items():
        if (held.text, is_off(test)) not in known:
            push.tests.setdefault(test, held)


def changed(root: Path, tips: Iterable[str]) -> Changed:
    push = Changed({}, set(), [], [])
    for tip in tips:
        for commit, message, names in red_runs.commits(root, f"origin/{red_runs.MAIN}..{tip}"):
            if citations.NO_CLAUSE_LINE.search(message):
                continue
            files = [name for name in names if name.endswith(SOURCES)]
            push.excused.extend(EXCUSED.findall(message))
            push.code.extend(name for name in files if name.startswith(f"{CODE}/"))
            tests = [name for name in files if name.startswith("test/")]
            if tests:
                compared(root, commit, tests, push)
    return push


def readings(scratch: Path) -> tuple[dict[str, int], dict[str, str]]:
    told = design_readings.entries(scratch)
    shown, outcomes = dict[str, int](), dict[str, str]()
    for text in design_tests.designs(scratch).values():
        outcome = design_readings.agreed(told.get(design_readings.key_of(text), []), text)
        if outcome not in (None, design_readings.OPEN):
            outcomes[" ".join(design_readings.stripped(text).split())] = str(outcome)
            for test, _ in design_tests.MARK.findall(text):
                shown[test] = shown.get(test, 0) + 1
    return shown, outcomes


def is_excused(test: str, held: Held, push: Changed) -> bool:
    asked = any(fnmatch.fnmatchcase(test, each) for each in push.excused)
    return asked and (held.designs() <= push.before or bool(CALLS_C.search(held.text)))


def prints_another(held: Held, outcomes: Mapping[str, str]) -> bool:
    told = [outcomes[design].partition(" ") for design in held.designs() if design in outcomes]
    return any(kind == "prints" and not held.prints(json.loads(text)) for kind, _, text in told)


def missing(root: Path, tips: Iterable[str], scratch: Path | None) -> list[str]:
    if scratch is None:
        return [design_tests.NO_SCRATCH]
    tips = list(tips)
    push, there = changed(root, tips), design_tests.written(root, tips)
    shown, outcomes = readings(scratch)
    fewer, otherwise = list[str](), list[str]()
    for test, held in push.tests.items():
        needed, had = max(1, len(held.designs())), shown.get(test, 0)
        if test in there and had < needed and not is_excused(test, held, push):
            fewer.append(f"{test} ({had} of {needed})")
        if test in there and prints_another(held, outcomes):
            otherwise.append(test)
    alone = [] if push.tests or CODE in push.excused else sorted(set(push.code))
    return [
        said.format(scratch=scratch, names=red_runs.told_short(names))
        for said, names in ((FEWER, fewer), (OTHERWISE, otherwise), (NO_TEST, alone))
        if names
    ]
