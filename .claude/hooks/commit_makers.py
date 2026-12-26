from collections.abc import Iterable, Sequence
from pathlib import Path

import commit_files
from commit_files import GitCall, Syntax
from shell_reader import Token

AM = Syntax({"S": "gpg-sign"}, ("abort", "quit", "show-current-patch"), ())
MERGE = Syntax(
    {
        "F": "file",
        "S": "gpg-sign",
        "X": "strategy-option",
        "m": "message",
        "r": "rebase",
        "s": "strategy",
    },
    (
        "abort",
        "commit",
        "dry-run",
        "ff",
        "ff-only",
        "no-commit",
        "no-ff",
        "no-rebase",
        "no-squash",
        "quit",
        "rebase",
        "squash",
    ),
    ("cleanup", "file", "into-name", "message", "strategy", "strategy-option"),
)
PICK = Syntax(
    {"S": "gpg-sign", "X": "strategy-option", "m": "mainline", "n": "no-commit"},
    ("abort", "commit", "no-commit", "quit"),
    ("cleanup", "empty", "mainline", "strategy", "strategy-option"),
)
OTHER = Syntax({}, ("dry-run",), ())
REBASE = Syntax(
    {"S": "gpg-sign", "X": "strategy-option", "s": "strategy", "x": "exec"},
    (),
    ("empty", "exec", "onto", "strategy", "strategy-option", "whitespace"),
)
MAKERS = {
    "am": AM,
    "cherry-pick": PICK,
    "citool": OTHER,
    "fast-import": OTHER,
    "filter-branch": OTHER,
    "gui": OTHER,
    "history": OTHER,
    "merge": MERGE,
    "pull": MERGE,
    "quiltimport": OTHER,
    "replay": OTHER,
    "revert": PICK,
    "subtree": OTHER,
}
MAKES_NONE = {
    "abort",
    "dry-run",
    "ff-only",
    "h",
    "help",
    "no-commit",
    "quit",
    "rebase",
    "show-current-patch",
    "squash",
}
TAKEN_BACK = {
    "ff-only": {"ff", "no-ff"},
    "no-commit": {"commit"},
    "rebase": {"no-rebase"},
    "squash": {"no-squash"},
}
REBASES = {"", "interactive", "merges", "true"}
WAYS = {
    "am": "Apply the patch with git apply --index",
    "cherry-pick": "Run it with --no-commit",
    "merge": "Run it with --no-commit, or with --ff-only when it is to make no commit",
    "pull": "Run it with --ff-only or --rebase, or fetch and then merge with --no-commit",
    "revert": "Run it with --no-commit",
}


def makes_commit(call: GitCall) -> bool:
    given, _ = commit_files.options(call.words, MAKERS[call.name])
    names = set(given)
    if {call.filled(kind) for kind in given.get("rebase", ())} - REBASES:
        names.add("no-rebase")
    return not any(
        names.isdisjoint(TAKEN_BACK.get(option, ())) for option in MAKES_NONE & names
    )


def executed(name: str, words: Iterable[Token]) -> Sequence[Token]:
    return commit_files.options(words, REBASE)[0].get("exec", []) if name == "rebase" else []


def problems(calls: Iterable[GitCall], root: Path) -> list[str]:
    names = dict.fromkeys(
        call.name
        for call in calls
        if call.name in MAKERS and commit_files.places(call, root) and makes_commit(call)
    )
    return [
        f"git {name} would make a commit unjudged, since the hooks judge git commit alone."
        f" {WAYS.get(name, 'Stage the change')}, then commit what is staged with git commit in a"
        " call of its own, also in place of --continue once a conflict is resolved."
        for name in names
    ]
