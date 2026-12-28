import dataclasses
import os
import re
from collections.abc import Callable, Mapping, Sequence
from pathlib import Path

import citations
import commit_files
import commit_makers
import file_lists
import git_paths
import rules
import script_files
from commit_files import Syntax
from git_paths import Given
from program_writes import Target
from shell_reader import Token
from shell_steps import Shell

LIST = "pathspec-from-file"
WHOLE = ":/"
LINE_ENDS = re.compile(r"[\r\n\0]+")
COMMANDS = re.compile(r"\$\(|`")
CODES = range(256)
MOVING = {"FETCH_HEAD"}
HELP = {"h", "help"}
FOLDERS = ("--", *(WHOLE + folder for folder in citations.CHANGE_SCOPE))
LOST = ("status", "--porcelain", "--untracked-files=all", "--ignored", *FOLDERS)
JUDGED = ("--not", "HEAD", "origin/main")
THROWS = {"discard-changes", "force", "patch"}
GOES = Syntax(
    {**commit_files.MOVE.letters, "W": "worktree", "f": "force", "n": "dry-run", "p": "patch"},
    ("cached", "discard-changes", "dry-run", "force", "patch", "staged", "worktree"),
    commit_files.MOVE.valued,
)
RESET = Syntax({}, ("hard", "keep", "merge", "mixed", "soft"), (LIST,))
STASH = Syntax(
    {"m": "message", "p": "patch"},
    ("include-untracked", "index", "patch", "staged"),
    ("message", LIST),
)
INDEX = Syntax({"a": "all"}, ("all", "stdin", "temp"), ("prefix", "stage"))
CLEAN = Syntax({"e": "exclude", "n": "dry-run"}, ("dry-run",), ("exclude",))
READ = Syntax({"n": "dry-run", "u": "update"}, ("dry-run",), ("index-output", "prefix"))
PLAIN = Syntax({}, ("dry-run",), ())
Question = tuple[str, ...]
Found = Sequence[str | Question | Target]


@dataclasses.dataclass(frozen=True)
class Call:
    shell: Shell
    folders: Sequence[Path | None]
    options: Mapping[str, Sequence[str]]
    names: Sequence[str]
    paths: Sequence[str]

    def has(self, *options: str) -> bool:
        return not self.options.keys().isdisjoint(options)

    def finds(self, question: Question) -> bool:
        return any(folder is None or answers(folder, question) for folder in self.folders)

    def is_path(self, name: str) -> bool:
        return all(folder is not None and is_path(folder, name) for folder in self.folders)


Judge = Callable[[Call], Found]


def is_path(folder: Path, name: str) -> bool:
    asked = ("ls-files", "--error-unmatch", "--", name)
    return os.path.lexists(folder / name) or rules.run_git(folder, asked, CODES).returncode != 1


def answers(folder: Path, question: Question) -> bool:
    if any("$" in word or word in MOVING for word in question):
        return True
    said = rules.run_git(folder, question, CODES)
    lines = said.stdout.splitlines()
    if question[0] == "stash":
        lines = [line for line in lines if line.lstrip('"').startswith(citations.CHANGE_SCOPE)]
    return bool(said.returncode or lines)


def brought(names: Sequence[str]) -> list[Question]:
    asked = ["@{-1}" if name == "-" else name for name in names]
    return [("rev-list", "-1", "--full-history", *asked, *JUDGED, *FOLDERS)] if names else []


def carried(names: Sequence[str]) -> list[Question]:
    look = ("log", "--no-walk", "-m", "--first-parent", "--format=", "--name-only")
    return [(*look, *names, *FOLDERS)] if names else []


def in_list(call: Call) -> Found:
    asked = call.options.get(LIST, ["-"])[-1]
    if asked == "-":
        texts = [text for given in call.shell.stdin_texts() for text in given or ()]
        if not texts:
            return file_lists.upstream(call.shell) or [WHOLE]
    else:
        texts = []
        for folder in call.folders:
            path = Path(os.path.normpath((folder or Path("/")) / asked))
            kept = call.shell.command.files.texts.get(path)
            read = [*(kept or ()), *script_files.on_disk(path)]
            if folder is None or kept == [] or not read or any(map(COMMANDS.search, kept or ())):
                return [WHOLE]
            texts += read
    names = [name for text in texts for name in LINE_ENDS.split(text) if name]
    return [WHOLE] if any(name.startswith('"') for name in names) else names


def checkout(call: Call) -> Found:
    if call.has(LIST):
        return in_list(call)
    made = call.has("branch", "orphan")
    if call.paths or not made and (call.names[1:] or any(map(call.is_path, call.names))):
        return []
    return [LOST] * call.has(*THROWS) + brought(call.names)


def switch(call: Call) -> Found:
    return [WHOLE] if call.has("orphan") else [LOST] * call.has(*THROWS) + brought(call.names)


def restore(call: Call) -> Found:
    if call.has("staged") and not call.has("worktree"):
        return []
    if call.has(LIST):
        return in_list(call)
    if not call.has("patch") or call.names or call.paths:
        return []
    return [LOST, *brought(call.options.get("source", ()))]


def remove(call: Call) -> Found:
    return in_list(call) if call.has(LIST) and not call.has("cached", "dry-run") else []


def reset(call: Call) -> Found:
    if call.has("hard", "merge"):
        return [LOST, *brought(call.names)]
    return brought(call.names) if call.has("keep") else []


def stash(call: Call) -> Found:
    asked, *names = [*call.names, *call.paths] if call.names else ["push", *call.paths]
    if asked == "push" and call.has(LIST):
        return in_list(call)
    if asked in ("push", "save"):
        named = asked == "push" and names and not call.has("patch")
        return names if named else [LOST]
    if asked not in commit_files.STASHES:
        return []
    kept = names[asked == "branch":][:1]
    base = brought([f"{kept[0] if kept else 'stash@{0}'}^"]) if asked == "branch" else []
    return [("stash", "show", "--include-untracked", "--name-only", *kept), *base]


def read_tree(call: Call) -> Found:
    if not call.has("update") or call.has("dry-run"):
        return []
    return [WHOLE] if call.has("prefix") else [LOST, *brought(call.names)]


def checkout_index(call: Call) -> Found:
    if call.has("temp"):
        return []
    if call.has("prefix"):
        return [f":(top){call.options['prefix'][-1]}"]
    if call.has("stdin"):
        return in_list(call)
    return [LOST] if call.has("all") else [*call.names, *call.paths]


def clean(call: Call) -> Found:
    leaves = call.has("dry-run") or not call.finds(LOST)
    return [] if leaves else [*call.names, *call.paths] or ["."]


def merge(call: Call) -> Found:
    if call.has("continue", "quit"):
        return []
    return [LOST] if call.has("abort") else brought(call.names or ["@{u}"])


def pick(call: Call) -> Found:
    if call.has("abort", "continue", "skip"):
        return [LOST]
    return [] if call.has("quit") else carried(call.names)


def rebase(call: Call) -> Found:
    if call.has("continue", "edit-todo", "quit", "show-current-patch"):
        return []
    if call.has("abort", "skip"):
        return [LOST]
    onto = [*call.options.get("onto", ()), *call.names]
    return brought(onto if onto or call.has("root") else ["@{u}"])


def pull(call: Call) -> Found:
    return [] if call.has("dry-run") else [WHOLE]


def bisect(call: Call) -> Found:
    looks = call.names[:1] in (["log"], ["run"], ["view"], ["visualize"])
    return [] if looks else brought(call.names[1:])


def sparse(call: Call) -> Found:
    return [] if call.names[:1] in ([], ["check-rules"], ["list"]) else [WHOLE]


def whole(_: Call) -> Found:
    return [WHOLE]


JUDGES: dict[str, tuple[Syntax, Judge]] = {
    "bisect": (PLAIN, bisect),
    "checkout": (GOES, checkout),
    "checkout-index": (INDEX, checkout_index),
    "cherry-pick": (commit_makers.PICK, pick),
    "clean": (CLEAN, clean),
    "filter-branch": (PLAIN, whole),
    "merge": (commit_makers.MERGE, merge),
    "mergetool": (PLAIN, whole),
    "pull": (commit_makers.MERGE, pull),
    "quiltimport": (PLAIN, whole),
    "read-tree": (READ, read_tree),
    "rebase": (commit_makers.REBASE, rebase),
    "reset": (RESET, reset),
    "restore": (GOES, restore),
    "revert": (commit_makers.PICK, pick),
    "rm": (GOES, remove),
    "sparse-checkout": (PLAIN, sparse),
    "stash": (STASH, stash),
    "subtree": (PLAIN, whole),
    "switch": (GOES, switch),
}


def called(shell: Shell, given: Given, rest: Sequence[Token]) -> Call:
    words = [Token(shell.variables.filled(word)) for word in rest[1:]]
    ahead = words[:words.index(Token("--"))] if "--" in words else words
    options, names = commit_files.options(ahead, JUDGES[rest[0]][0])
    own = all(
        git_paths.setting(shell, given, each) is None
        for each in (git_paths.WORK_TREE, git_paths.GIT_DIR)
    )
    folders = [place.start if own else None for place in git_paths.places(shell, given)]
    return Call(shell, folders, options, names, words[len(ahead) + 1:])


def changed(shell: Shell, given: Given, rest: Sequence[Token]) -> list[Target]:
    tops = [place.top for place in git_paths.places(shell, given)]
    if rest[0] not in JUDGES or not any(top is None or shell.holds(top) for top in tops):
        return []
    call = called(shell, given, rest)
    found = [] if call.has(*HELP) else JUDGES[rest[0]][1](call)
    targets = [each for each in found if isinstance(each, Target)]
    names = [each for each in found if isinstance(each, str)]
    if any(call.finds(each) for each in found if isinstance(each, tuple)):
        names.append(WHOLE)
    if names:
        targets += git_paths.covered(shell, given, [rest[0], *map(Token, names)])
    return targets


def runs(words: Sequence[Token]) -> list[str]:
    rest = git_paths.parts(words)[1]
    if rest[:2] == ["bisect", "run"]:
        return [" ".join(rest[2:])]
    return [*commit_makers.executed(rest[0], rest[1:])] if rest else []
