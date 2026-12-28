import os
import re
from collections.abc import Iterable, Sequence
from pathlib import PurePath

CHECK = re.compile(
    r"(?:run-)?clang-tidy[\w.-]*"
    r"|assert[-_]cpp[-_][\w.-]+"
    r"|assert_tests_are_in_their_tier[\w.-]*"
)
CHECK_IN_A_WORD = re.compile(r"clang-tidy|assert[-_]cpp[-_]|assert_tests_are_in_their_tier")
CHECK_MENTION = re.compile(
    r"(?<![\w.-])(?:(?:run-)?clang-tidy(?![\w-]*\.ya?ml)|assert-cpp-definition-is-used(?![\w-]))"
    r"|\s-m\s+assert_(?:cpp_|tests_are_in_their_tier)"
)
INTERPRETER = re.compile(r"python3?(?:\.\d+)?|bash|sh|zsh")
INSTALLERS = {
    "apt",
    "apt-get",
    "brew",
    "cmake",
    "docker",
    "make",
    "ninja",
    "pip",
    "pip3",
    "pipx",
    "podman",
    "port",
}
NO_LOCAL_CHECKS = (
    "clang-tidy, the assert-cpp-* programs and assert_tests_are_in_their_tier are neither"
    " installed nor run on this machine, by the user's choice, since each takes very long: CI's"
    " lint-src-with-clang-tidy-scan-verdict, lint-tests-with-clang-tidy-scan-verdict,"
    " assert-cpp-definition-is-used-* and assert-*-tests-are-*-tests jobs check every change. Read"
    " the change against etc/clang_tidy/src.yml and etc/clang_tidy/test_src.yml instead, search"
    " for a use of each definition it adds or leaves behind, keep each test within its tier, and"
    " let CI's run judge it."
)


def runs_check(words: Sequence[str]) -> bool:
    if not words:
        return False
    name = os.path.basename(words[0])
    if CHECK.fullmatch(name):
        return True
    if INTERPRETER.fullmatch(name):
        script = next((word for word in words[1:] if not word.startswith("-")), "")
        return any(CHECK.fullmatch(part) for part in PurePath(script).parts)
    return name in INSTALLERS and any(CHECK_IN_A_WORD.search(word) for word in words[1:])


def problems(visible: str, programs: Iterable[Sequence[str]] | None) -> list[str]:
    if programs is None:
        return [NO_LOCAL_CHECKS] if CHECK_MENTION.search(visible) else []
    return [NO_LOCAL_CHECKS] if any(runs_check(words) for words in programs) else []
