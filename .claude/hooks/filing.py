import json
import re
from collections.abc import Iterable, Iterator, Sequence
from pathlib import Path

import red_runs
import rules
import shell_reader
from shell_reader import Token

DECISION = "needs decision"
MENTIONED = re.compile(r"\bgh[\s\\]+issue[\s\\]+(?:create|new)\b")
CREATIONS = (["gh", "issue", "create"], ["gh", "issue", "new"])
ELSEWHERE = re.compile(r" (?:-R ?|--repo[ =])(?!(?:\S+/)?deltahdl/deltahdl )\S+ ")
REFUSAL = (
    "This command files an issue that does not carry the label 'needs decision' while the next push"
    " is being worked on: the last push has its verdict, and there are changes not yet pushed. A"
    " finding made now is fixed with its tests in this push and gets no issue. Only one made after"
    " a push has gone out, before work on the next begins, is filed to be fixed in that next push."
    " One that needs a person's decision is filed at any time, with --label 'needs decision'"
    " written out beside every other label it needs. An issue for another repository names it with"
    " --repo."
)
UNREAD = (
    "The hook cannot split this command into its words, so it cannot tell which labels the issue it"
    " files would carry: run gh issue create in a call of its own, its body in a file."
)


def commands(tokens: Iterable[Token]) -> Iterator[Sequence[str]]:
    for item in shell_reader.items(tokens):
        if isinstance(item, Token):
            continue
        for word in item:
            for nested in word.nested:
                yield from commands(nested)
        words = shell_reader.split_redirects(item)[0]
        while words and words[0] in shell_reader.KEYWORDS:
            words = words[1:]
        yield words


def files_a_finding(words: Sequence[str]) -> bool:
    return (
        list(words[:3]) in CREATIONS
        and not any(DECISION in re.split("[,=]", word) for word in words)
        and not ELSEWHERE.search(" ".join(words) + " ")
    )


def next_push_begun(root: Path) -> bool:
    pushed = rules.git(root, "rev-parse", f"origin/{red_runs.MAIN}")
    record = red_runs.record_path(root)
    if not record.is_file() or json.loads(record.read_text())["sha"] != pushed.strip():
        return False
    changed = rules.git(root, "status", "--porcelain", "--untracked-files=no")
    return bool(changed) or rules.git(root, "rev-parse", "HEAD") != pushed


def refusals(command: str) -> list[str]:
    try:
        found = any(files_a_finding(words) for words in commands(shell_reader.read(command)))
    except ValueError:
        return [UNREAD]
    return [REFUSAL] if found else []


def problems(root: Path, command: str) -> list[str]:
    if MENTIONED.search(command) and next_push_begun(root):
        return refusals(command)
    return []
