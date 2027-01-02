import os
import re
from collections.abc import Callable, Iterable, Sequence
from pathlib import Path

BUILDING_STEPS = {"build", "test", "run"}
LOCAL_BUILD = re.compile(
    r"(?:(?:^|[;&|(`]|\b(?:do|then|else)\s)\s*"
    r"|\b(?:python3?(?:\.\d+)?|bash|sh|zsh)\s+(?:-\w+\s+)*)"
    r"[\w./-]*local_build\.py[\"']?\s+(?:build|test|run)\b",
    re.M,
)
BUILD_PROGRAM = re.compile(
    r"(?:cmake|ctest|ninja|g?make|clang(?:\+\+)?|gcc|g\+\+|c\+\+|cc)(?:-\d+(?:\.\d+)*)?"
)
INTERPRETER = re.compile(r"python3?(?:\.\d+)?|bash|sh|zsh")
SCRIPT_BUILD = re.compile(
    r"local_build\.py\W+(?:build|test|run)\b"
    r"|^\s*(?:exec\s+)?(?:\S*/)?(?:cmake|ctest|ninja|g?make)\b",
    re.M,
)
BUILD_MENTION = re.compile(r"(?<![\w.-])(?:cmake|ctest|ninja)(?![\w.-])")
NO_LOCAL_BUILD = (
    "deltahdl is not built on this machine, by the user's choice: local_build.py build, test and"
    " run are refused, and so is any cmake, ctest, ninja, make or compiler run, typed here or"
    " inside a script this command runs, and a script that calls local_build.py. Trace the change"
    " through the code it reaches, write its tests with the values the standard requires, and let"
    " CI's run of the push build and test it, even when that run shows deltahdl broken."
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
        return len(rest) > 1 and rest[1] in BUILDING_STEPS
    return script_builds(filled(rest[0]))


def runs_build(words: Sequence[str], filled: Callable[[str], str]) -> bool:
    if not words:
        return False
    name = os.path.basename(words[0])
    if BUILD_PROGRAM.fullmatch(name):
        return True
    if name == "local_build.py":
        return len(words) > 1 and words[1] in BUILDING_STEPS
    return bool(INTERPRETER.fullmatch(name)) and interpreter_builds(words, filled)


def problems(
    visible: str,
    programs: Iterable[Sequence[str]] | None,
    filled: Callable[[str], str] | None,
) -> list[str]:
    if programs is None or filled is None:
        found = LOCAL_BUILD.search(visible) or BUILD_MENTION.search(visible)
        return [NO_LOCAL_BUILD] if found else []
    if LOCAL_BUILD.search(visible) or any(runs_build(words, filled) for words in programs):
        return [NO_LOCAL_BUILD]
    return []
