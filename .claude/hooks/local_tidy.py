import os
import re
from collections.abc import Iterable, Sequence

LOCAL_TIDY = re.compile(
    r"(?:(?:^|[;&|(`]|\b(?:do|then|else)\s)\s*|\bpython3?(?:\.\d+)?\s+)"
    r"[\w./-]*local_build\.py[\"']?\s+tidy\b",
    re.M,
)
TIDY_PROGRAM = re.compile(r"(?:run-)?clang-tidy[\w.-]*")
TIDY_MENTION = re.compile(r"(?<![\w.-])(?:run-)?clang-tidy(?![\w-]*\.ya?ml)")
INTERPRETER = re.compile(r"python3?(?:\.\d+)?|bash|sh|zsh")
TIDY_INSTALLERS = {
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
NO_LOCAL_TIDY = (
    "clang-tidy is neither built nor run on this machine, by the user's choice: CI's"
    " lint-src-with-clang-tidy and lint-tests-with-clang-tidy-scan-verdict jobs lint every"
    " change, and local_build.py tidy is refused with them. Read the change against"
    " etc/clang_tidy/src.yml and etc/clang_tidy/test_src.yml instead, and let CI's run judge it."
)


def runs_tidy(words: Sequence[str]) -> bool:
    if not words:
        return False
    name = os.path.basename(words[0])
    if TIDY_PROGRAM.fullmatch(name):
        return True
    if INTERPRETER.fullmatch(name):
        script = next((word for word in words[1:] if not word.startswith("-")), "")
        return bool(TIDY_PROGRAM.fullmatch(os.path.basename(script)))
    return name in TIDY_INSTALLERS and any("clang-tidy" in word for word in words[1:])


def problems(visible: str, programs: Iterable[Sequence[str]] | None) -> list[str]:
    if programs is None:
        return [NO_LOCAL_TIDY] if TIDY_MENTION.search(visible) else []
    if LOCAL_TIDY.search(visible) or any(runs_tidy(words) for words in programs):
        return [NO_LOCAL_TIDY]
    return []
