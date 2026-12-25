import os
import re
from collections.abc import Callable, Iterable, Sequence
from pathlib import Path

REFUSED_STEPS = {"run", "tidy"}
LOCAL_BUILD = re.compile(
    r"(?:(?:^|[;&|(`]|\b(?:do|then|else)\s)\s*"
    r"|\b(?:python3?(?:\.\d+)?|bash|sh|zsh)\s+(?:-\w+\s+)*)"
    r"[\w./-]*local_build\.py[\"']?\s+(build|test|run|tidy)\b",
    re.M,
)
REPEATER = re.compile(r"[;\n]\s*do\b|\bxargs\b|\bparallel\s")
BUILD_PROGRAM = re.compile(
    r"(?:cmake|ctest|ninja|g?make|clang(?:\+\+)?|gcc|g\+\+|c\+\+|cc)(?:-\d+(?:\.\d+)*)?"
)
INTERPRETER = re.compile(r"python3?(?:\.\d+)?|bash|sh|zsh")
SCRIPT_BUILD = re.compile(
    r"local_build\.py\W+(?:build|test|run|tidy)\b"
    r"|^\s*(?:exec\s+)?(?:\S*/)?(?:cmake|ctest|ninja|g?make)\b",
    re.M,
)
BUILD_MENTION = re.compile(r"(?<![\w.-])(?:cmake|ctest|ninja)(?![\w.-])")
ONLY_CHOSEN_TARGETS = (
    "On this machine deltahdl is built only by local_build.py build and test, for at most 60 single"
    " targets a call, by the user's choice: local_build.py run and tidy are refused, and so is any"
    " cmake, ctest, ninja, make or compiler run, typed here or inside a script this command runs,"
    " and a script that calls local_build.py. Name the test targets the change touches in one call"
    " of local_build.py test typed here, and let CI's run of the push build and test the rest."
)
ONE_CALL = (
    "This command calls local_build.py build or test more than once, or from a loop or xargs, which"
    " gets round the 60 targets a call may have. Name every target the change touches in one call,"
    " which builds them together and runs them as many at a time as there are cores, and leave what"
    " does not fit to CI."
)


def script_builds(path: str) -> bool:
    if "$" in path or not Path(path).is_file():
        return False
    return bool(SCRIPT_BUILD.search(Path(path).read_text(errors="replace")))


def interpreter_builds(words: Sequence[str], filled: Callable[[str], str]) -> bool:
    if "-c" in words[1:]:
        given = words.index("-c") + 1
        return given < len(words) and bool(SCRIPT_BUILD.search(words[given]))
    rest = [word for word in words[1:] if not word.startswith("-")]
    if not rest:
        return False
    if os.path.basename(rest[0]) == "local_build.py":
        return len(rest) > 1 and rest[1] in REFUSED_STEPS
    return script_builds(filled(rest[0]))


def runs_refused_build(words: Sequence[str], filled: Callable[[str], str]) -> bool:
    if not words:
        return False
    name = os.path.basename(words[0])
    if BUILD_PROGRAM.fullmatch(name):
        return True
    if name == "local_build.py":
        return len(words) > 1 and words[1] in REFUSED_STEPS
    return bool(INTERPRETER.fullmatch(name)) and interpreter_builds(words, filled)


def problems(
    visible: str,
    programs: Iterable[Sequence[str]] | None,
    filled: Callable[[str], str] | None,
) -> list[str]:
    steps = LOCAL_BUILD.findall(visible)
    if programs is None or filled is None:
        return [ONLY_CHOSEN_TARGETS] if steps or BUILD_MENTION.search(visible) else []
    if REFUSED_STEPS & set(steps) or any(runs_refused_build(words, filled) for words in programs):
        return [ONLY_CHOSEN_TARGETS]
    if len(steps) > 1 or steps and REPEATER.search(visible):
        return [ONE_CALL]
    return []
