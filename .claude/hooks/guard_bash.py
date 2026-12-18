import dataclasses
import itertools
import os
import re
import shlex
import shutil
import subprocess
from collections.abc import Callable, Iterable, Iterator, Sequence
from pathlib import Path

import citations
import comments
import filing
import mechanical
import red_runs
import rules
import shell_reader
import shell_variables
from shell_reader import Token

State = tuple[Path | None, str]
Texts = list[list[str] | None]
Read = Callable[[str], list[str] | None]

CLOSING = re.compile(
    r"(?i)\b(fix(?:e[sd])?|close[sd]?|resolve[sd]?)\b:?\s+(?:[\w.-]+/[\w.-]+)?#(\d+)"
)
ISSUE_NUMBER = re.compile(r"(?<![\w&])#\d+\b")
REFS_LINE = re.compile(r"^Refs\b.*$", re.M)
REFS_EXACT = re.compile(r"^Refs #\d+$")
SHORT_SHA = (
    re.compile(r"--commit[= ]\s*[\"']?([0-9a-fA-F]{6,39})(?![0-9a-zA-Z])"),
    re.compile(r"head_sha=([0-9a-fA-F]{6,39})(?![0-9a-zA-Z])"),
    re.compile(r"\bgh\s+run\s+list\b[^;&|\n]*?\s-c\s+[\"']?([0-9a-fA-F]{6,39})(?![0-9a-zA-Z])"),
)
COMMAND_START = r"(?:^|[;&|(`]|\b(?:do|then|else)\s)\s*"
LOCAL_BUILD = re.compile(
    r"(?:(?:^|[;&|(`]|\b(?:do|then|else)\s)\s*|\bpython3?(?:\.\d+)?\s+)"
    r"[\w./-]*local_build\.py[\"']?\s+(test|build)\b",
    re.M,
)
REPEATER = re.compile(r"[;\n]\s*do\b|\bxargs\b|\bparallel\s")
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
    " lint-src-with-clang-tidy and lint-tests-with-clang-tidy jobs lint every change, and"
    " local_build.py tidy is refused with them. Read the change against etc/clang_tidy/src.yml"
    " and etc/clang_tidy/test_src.yml instead, and let CI's run judge it."
)
GIT = COMMAND_START + r"git\s+(?:-[Cc]\s+\S+\s+)*"
COMMIT = re.compile(GIT + r"commit\b", re.M)
PUSH = re.compile(GIT + r"push\b([^;&|\n]*)", re.M)
ADD = re.compile(GIT + r"add\s+([^;&|\n<>]+)", re.M)
GH_ISSUE = re.compile(
    COMMAND_START + r"gh\s+issue\s+(create|edit|view|close|reopen|comment)\b([^;&|\n]*)", re.M
)
HEREDOC_START = re.compile(r"(?<!<)<<-?(?!<)\s*(['\"]?)([A-Za-z_]\w*)\1")
HEREDOC = re.compile(
    r"\bcommit\b[^\n]*?-F\s*-[^\n]*?<<-?\s*(['\"]?)(\w+)\1[^\n]*\n(.*?)\n\2[ \t]*(?:\n|$)", re.S
)
MESSAGE_ARG = re.compile(r"\s-m\s*(\"(?:\\.|[^\"\\])*\"|'[^']*')")
MESSAGE_FILE = re.compile(r"\s-F\s*(?!-\s)([^\s;&|]+)")
WRITE_HINT = re.compile(
    r"open\([^)]*[\"'][wa]b?\+?[\"']|\bsed\s+-i|clang-format\s[^|;&\n]*-i\b|\btee\s|\bcp\s|\bmv\s"
    r"|\bgit\s+(?:checkout|restore|apply|update-index)\b|\bpatch\s"
)
REDIRECT = re.compile(r">>?\s*[\"']?([^\s\"';&|]+)")
TOUCHED = re.compile(r"(?:^|[\s\"'=/])((?:src|test/src)/[\w./+-]+\.\w+)")
DELETE_HINT = re.compile(r"(?<![-\w])rm\s|\bgit\s+rm\b|\bunlink\b")
SCOPED = re.compile(r"(?:^|[\s\"'=/:])((?:src|test/src|lib/cpp)/[\w./+-]+\.\w+)")
OPAQUE = {
    "python",
    "python3",
    "perl",
    "ruby",
    "node",
    "sh",
    "bash",
    "zsh",
    "awk",
    "gawk",
    "xargs",
    "find",
    "eval",
    "source",
    ".",
}
FOLDER_CHANGES = {"cd", "pushd", "popd"}
SHELL_CHANGES = {"source", ".", "eval"}
BACK = "-"
GATES = {"&&": "fail", "||": "ok"}
UNREAD_PATCH = "the files of a patch the hook cannot read"
UNRESOLVED = " (from a folder the hook cannot resolve)"
UNNAMED = " (a path the hook cannot resolve)"
WRITE_IT_OUT = (
    "Write the path out in full, or in a variable that this command sets to one plain value, so"
    " that the hook can tell which file it is. If it is a source file, show the clauses the change"
    " is held against and declare them with python3 .claude/scripts/lrm.py work first."
)
SHOWN_PATHS = 6
PATCH_HEADER = re.compile(
    r"^(?:diff --git (\S+) (\S+)|(?:---|\+\+\+) (\S+)|(?:rename|copy) (?:from|to) (.+))$", re.M
)
GIT_PATCHES = {"apply", "am"}
GIT_LOOKS = {"--check", "--stat", "--numstat", "--summary", "--show-current-patch"}
AM_RESUMES = {"--continue", "--skip", "--abort", "--quit", "--resolved", "-r", "--retry"}
PATCH_LOOKS = {"--dry-run", "-C", "--check"}
PATCH_VALUES = {
    "-p": "strip",
    "-i": "input",
    "-o": "output",
    "-d": "directory",
    "-r": "reject",
    "--strip": "strip",
    "--input": "input",
    "--output": "output",
    "--directory": "directory",
    "--reject-file": "reject",
    "-B": "prefix",
    "-D": "define",
    "-F": "fuzz",
    "-V": "version",
    "-Y": "basename",
    "-z": "suffix",
    "-g": "get",
    "-x": "debug",
}
ASSIGNMENT = re.compile(r"^\w+=")
UNKNOWN = "$"
RUNNERS = {
    "env": ("aCPu", 0),
    "sudo": ("CDghpRrTtUu", 0),
    "command": ("", 0),
    "builtin": ("", 0),
    "nohup": ("", 0),
    "setsid": ("", 0),
    "time": ("fo", 0),
    "nice": ("n", 0),
    "exec": ("a", 0),
    "caffeinate": ("tw", 0),
    "stdbuf": ("eio", 0),
    "timeout": ("ks", 1),
    "gtimeout": ("ks", 1),
}
FOLDER_OPTION = re.compile(r"-[a-z0]*[CD]|--ch")
SPLIT_OPTION = re.compile(r"-[0iv]*S|--s")
CONTAINERS = {"docker", "podman"}
SED_IN_PLACE = re.compile(r"^-(?:i|-in-place|[a-zA-Z]*i)")
SED_SCRIPTS = {"-e", "-f", "--expression", "--file"}
WHOLE_PATH = {"mv", "tee", "rm", "unlink"}
GIT_WHOLE_PATH = {"mv", "rm", "checkout", "restore", "update-index"}
WRITERS = WHOLE_PATH | OPAQUE | {"git", "patch", "cp", "sed", "clang-format"}
HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", re.M)
REMOVED_TEST = re.compile(r"^-\s*TEST(?:_F|_P)?\(\s*(\w+)\s*,\s*(\w+)", re.M)
ADDED_TEST = re.compile(r"^\+\s*TEST(?:_F|_P)?\(\s*(\w+)\s*,\s*(\w+)", re.M)
ADDED_DISABLED = re.compile(r"^\+.*\b(DISABLED_\w+)", re.M)
COMMENT_SCOPE = ("src/", "test/", "lib/", "scripts/", "etc/", ".github/actions/")
COMMENT_FILES = {"CMakeLists.txt", ".github/workflows/deltahdl.yml"}
COMMENT_EXEMPT = {
    "vpi_user.h",
    "sv_vpi_user.h",
    "vpi_compatibility.h",
    "svdpi.h",
    "svdpi_src.h",
    "svdpi_sv31a.h",
}
COMMENT_EXEMPT_PATHS = {"test/src/e2e/source_text_comments_only.sv"}
SIZED_SCOPE = ("src/", "test/", "lib/cpp/")
SIZED_SUFFIXES = (".cpp", ".h")
SIZE_EXEMPT = {"src/simulator/vpi_user.h"}
LINE_LIMIT = 1000


def parse_added(diff: str) -> set[int]:
    added: set[int] = set()
    for found in HUNK.finditer(diff):
        start = int(found.group(1))
        count = int(found.group(2) or "1")
        added.update(range(start, start + count))
    return added


def unquote(argument: str) -> str:
    if argument.startswith('"'):
        return argument[1:-1].replace('\\"', '"').replace("\\\\", "\\")
    return argument[1:-1]


def outside_heredocs(command: str) -> str:
    lines = command.split("\n")
    index = 0
    while index < len(lines):
        delimiters = [found.group(2) for found in HEREDOC_START.finditer(lines[index])]
        index += 1
        for delimiter in delimiters:
            while index < len(lines) and lines[index].strip() != delimiter:
                lines[index] = " " * len(lines[index])
                index += 1
            index += 1
    return "\n".join(lines)


def commit_message(command: str, visible: str, root: Path) -> str | None:
    called = COMMIT.search(visible)
    if called is None:
        return None
    start = called.start()
    found = HEREDOC.search(command, start)
    if found:
        return found.group(3)
    segment = command[start:]
    parts = [unquote(argument) for argument in MESSAGE_ARG.findall(segment)]
    if parts:
        return "\n\n".join(parts)
    named = MESSAGE_FILE.search(segment)
    if named:
        path = Path(named.group(1))
        path = path if path.is_absolute() else root / path
        if path.is_file():
            return path.read_text(errors="replace")
    return None


def message_problems(label: str, message: str) -> list[str]:
    problems = []
    for found in CLOSING.finditer(message):
        problems.append(
            f"{label}: '{found.group(0).strip()}' closes issue #{found.group(2)} by keyword when it"
            f" lands; name it on a line 'Refs #{found.group(2)}' and word the message so that no #N"
            " follows fix, close or resolve."
        )
    refs = [line.strip() for line in REFS_LINE.findall(message)]
    for line in refs:
        if not REFS_EXACT.match(line):
            problems.append(f"{label}: '{line}' is not of the form 'Refs #N' alone on its line.")
    if ISSUE_NUMBER.search(message) and not any(REFS_EXACT.match(line) for line in refs):
        problems.append(f"{label}: it names an issue but has no line 'Refs #N'.")
    return problems


def local_build_problems(command: str) -> list[str]:
    visible = outside_heredocs(command)
    calls = LOCAL_BUILD.findall(visible)
    if not calls:
        return []
    kinds = ", ".join(sorted(set(calls)))
    if len(calls) > 1:
        return [
            f"This command calls local_build.py {kinds} {len(calls)} times. Name every target in"
            " one call instead: local_build.py test T1 T2 ... builds them all in one parallel"
            " build and runs their binaries as many at a time as there are cores, and"
            " local_build.py build T1 T2 ... builds them in one parallel build; separate calls"
            " build and run them one after another."
        ]
    if REPEATER.search(visible):
        return [
            f"This command calls local_build.py {kinds} from a loop or xargs, which builds and runs"
            " the targets one after another. Name every target in one call instead: local_build.py"
            " test T1 T2 ... builds them in one parallel build and runs their binaries as many at"
            " a time as there are cores."
        ]
    return []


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


def program_words(tokens: Iterable[Token]) -> Iterator[Sequence[Token]]:
    for item in shell_reader.items(tokens):
        if isinstance(item, str) or not item:
            continue
        for inner in [tokens for word in item for tokens in word.nested]:
            yield from program_words(inner)
        args, _, _ = shell_reader.split_redirects(item)
        yield from program_readings(args)


def tidy_problems(command: str) -> list[str]:
    visible = outside_heredocs(command)
    reader = shell_reader.Reader(command)
    try:
        reader.tokens()
    except ValueError:
        return [NO_LOCAL_TIDY] if TIDY_MENTION.search(visible) else []
    if LOCAL_TIDY.search(visible) or any(runs_tidy(words) for words in program_words(reader.outer)):
        return [NO_LOCAL_TIDY]
    return []


def short_sha_problems(command: str) -> list[str]:
    if "gh " not in command and "api.github.com" not in command:
        return []
    problems = []
    for pattern in SHORT_SHA:
        for found in pattern.finditer(command):
            problems.append(
                f"'{found.group(1)}' is a short SHA: gh run list --commit and the runs API match"
                ' only the full 40-character SHA, so pass "$(git rev-parse HEAD)" or another'
                " full SHA from git rev-parse."
            )
    return problems


def status_paths(root: Path, argument: str) -> set[str]:
    listing = rules.git(root, "status", "--porcelain", "--untracked-files=all", "--", argument)
    return {line[3:].split(" -> ")[-1].strip('"') for line in listing.splitlines() if len(line) > 3}


class UnreadAdd(ValueError):
    pass


def added_paths(command: str, root: Path) -> set[str]:
    paths: set[str] = set()
    for found in ADD.finditer(command):
        try:
            arguments = shlex.split(found.group(1))
        except ValueError as error:
            raise UnreadAdd(f"git add {found.group(1).strip()} ({error})") from error
        for argument in arguments:
            if argument in ("-A", "--all", "-u", "--update"):
                paths |= status_paths(root, ".")
                continue
            if argument.startswith("-") or "$" in argument:
                continue
            candidate = Path(argument)
            if candidate.is_absolute():
                try:
                    candidate = candidate.resolve().relative_to(root.resolve())
                except ValueError:
                    continue
            if argument == "." or (root / candidate).is_dir():
                paths |= status_paths(root, str(candidate))
            else:
                paths.add(candidate.as_posix())
    return paths


def worktree_entry(root: Path, path: str) -> citations.Entry:
    full = root / path
    content = full.read_text(errors="replace") if full.is_file() else None
    if content is None:
        return (path, None, set(), "")
    if not rules.git_says(root, "ls-files", "--error-unmatch", "--", path):
        diff = "".join("+" + line + "\n" for line in content.splitlines())
        return (path, content, set(range(1, content.count("\n") + 2)), diff)
    diff = rules.git(root, "diff", "-U0", "HEAD", "--", path)
    return (path, content, parse_added(diff), diff)


def commit_entries(command: str, root: Path) -> list[citations.Entry]:
    staged = set(
        rules.git(root, "diff", "--cached", "--name-only", "--diff-filter=ACMR").splitlines()
    )
    adding = added_paths(command, root)
    entries: list[citations.Entry] = []
    for path in sorted(staged | adding):
        if path in adding:
            entries.append(worktree_entry(root, path))
            continue
        diff = rules.git(root, "diff", "-U0", "--cached", "--", path)
        entries.append((path, rules.git(root, "show", f":{path}"), parse_added(diff), diff))
    return entries


def push_entries(root: Path) -> tuple[list[citations.Entry], list[list[str]]]:
    base = "@{u}" if rules.git_says(root, "rev-parse", "--verify", "-q", "@{u}") else "origin/main"
    span = f"{base}..HEAD"
    entries: list[citations.Entry] = []
    for path in rules.git(root, "diff", "--name-only", "--diff-filter=ACMR", span).splitlines():
        diff = rules.git(root, "diff", "-U0", span, "--", path)
        entries.append((path, rules.git(root, "show", f"HEAD:{path}"), parse_added(diff), diff))
    log = rules.git(root, "log", "--format=%h%x00%B%x1e", span)
    messages = [
        record.strip("\n").split("\x00", 1) for record in log.split("\x1e") if "\x00" in record
    ]
    return entries, messages


def size_problems(path: str, content: str) -> list[str]:
    if not path.startswith(SIZED_SCOPE) or not path.endswith(SIZED_SUFFIXES) or path in SIZE_EXEMPT:
        return []
    count = content.count("\n")
    if count <= LINE_LIMIT:
        return []
    return [
        f"{path} has {count} lines, over the limit of {LINE_LIMIT}; split it into lettered files"
        " before adding to it."
    ]


def comment_problems(path: str, content: str, added: set[int]) -> list[str]:
    in_scope = path.startswith(COMMENT_SCOPE) or path in COMMENT_FILES
    if not in_scope or Path(path).name in COMMENT_EXEMPT or path in COMMENT_EXEMPT_PATHS:
        return []
    try:
        found = sorted(comments.comment_lines(path, content) & added)
    except comments.Unreadable as error:
        return [
            f"{path} cannot be read for comments ({error}); fix it so that it parses, then commit."
        ]
    if not found:
        return []
    shown = ", ".join(str(number) for number in found[:10])
    return [
        f"{path}: the change adds comments on line(s) {shown}; assert-no-comments fails on any"
        " comment."
    ]


def format_problems(root: Path, path: str, content: str) -> list[str]:
    if not path.startswith(SIZED_SCOPE) or not path.endswith(SIZED_SUFFIXES):
        return []
    binary = shutil.which("clang-format")
    if binary is None:
        return [
            f"{path} cannot be checked for format: clang-format is not on the PATH; install it,"
            " then commit."
        ]
    result = subprocess.run(
        [binary, "--style=google", f"--assume-filename={path}"],
        input=content, capture_output=True, text=True, errors="replace", cwd=root, check=False,
    )
    if result.returncode != 0:
        return [
            f"{path} cannot be checked for format: clang-format exited with status"
            f" {result.returncode}: {result.stderr.strip()[:300]}"
        ]
    if result.stdout == content:
        return []
    return [f"{path} is not formatted: run clang-format --style=google -i on it."]


def test_notes(path: str, diff: str) -> list[str]:
    if not path.startswith("test/") or not diff:
        return []
    notes = []
    removed = (
        {".".join(pair) for pair in REMOVED_TEST.findall(diff)}
        - {".".join(pair) for pair in ADDED_TEST.findall(diff)}
    )
    if removed:
        notes.append(
            f"{path} loses test(s) {', '.join(sorted(removed))}: the commit says what each"
            " asserted, what the standard requires and which remaining test shows each of its"
            " correct cases."
        )
    disabled = sorted(set(ADDED_DISABLED.findall(diff)))
    if disabled:
        notes.append(
            f"{path} adds {', '.join(disabled)}: a disabled test passes by never running; say why"
            " in the commit."
        )
    return notes


def tree_findings(root: Path, entries: Iterable[citations.Entry]) -> tuple[list[str], list[str]]:
    problems: list[str] = []
    notes: list[str] = []
    for path, content, added, diff in entries:
        if content is None:
            continue
        problems += size_problems(path, content)
        problems += comment_problems(path, content, added)
        problems += format_problems(root, path, content)
        notes += test_notes(path, diff)
    return problems, notes


def touches_scope(entries: Iterable[citations.Entry]) -> bool:
    return any(path.startswith(citations.CHANGE_SCOPE) for path, _, _, _ in entries)


def scope_commit_problems(
    data: rules.Event, message: str | None, entries: list[citations.Entry], visible: str, root: Path
) -> list[str]:
    if not touches_scope(entries):
        return []
    problems = citations.change_problems(data, "The commit")
    if citations.none_reason(data) is not None:
        problems += no_clause_problems(visible, root)
    if message is None:
        return problems + [
            "The commit changes deltahdl, and its message could not be read: pass it with -F - and"
            " a heredoc."
        ]
    return problems + citations.uncited_work_problems(data, "The commit message", message)


def no_clause_problems(visible: str, root: Path) -> list[str]:
    unstaged = sorted(
        path for path in added_paths(visible, root) if path.startswith(citations.CHANGE_SCOPE)
    )
    if unstaged:
        return [
            f"The commit adds {', '.join(unstaged[:SHOWN_PATHS])} as it runs, so the no-clause"
            " check cannot read them: stage them first, then commit."
        ]
    found = mechanical.staged_problems(root)
    if not found:
        return []
    shown = "; ".join(found[:SHOWN_PATHS])
    more = f"; and {len(found) - SHOWN_PATHS} more" if len(found) > SHOWN_PATHS else ""
    return [
        "The commit is declared with lrm.py work --none, but not every difference in it is"
        f" mechanical: {shown}{more}. Declare the clauses this change rests on instead, or take the"
        " other changes out."
    ]


def commit_findings(
    data: rules.Event, command: str, visible: str, root: Path
) -> tuple[list[str], list[str], bool]:
    problems: list[str] = []
    message = commit_message(command, visible, root)
    entries = commit_entries(visible, root)
    if message is not None:
        problems += message_problems("The commit message", message)
        if any(path.startswith(citations.CHANGE_SCOPE) for path, _, _, _ in entries):
            problems += citations.text_problems(data, "The commit message", message)
            problems += citations.behaviour_problems("The commit message", message)
    found, notes = tree_findings(root, entries)
    problems += found + citations.diff_problems(data, entries)
    problems += scope_commit_problems(data, message, entries, visible, root)
    return problems, notes, touches_scope(entries)


def change_findings(
    data: rules.Event, command: str, root: Path
) -> tuple[list[str], list[str], bool]:
    problems: list[str] = []
    notes: list[str] = []
    scoped = False
    visible = outside_heredocs(command)
    if COMMIT.search(visible):
        try:
            problems, notes, scoped = commit_findings(data, command, visible, root)
        except UnreadAdd as error:
            problems = [
                f"The hook cannot split the arguments of {error}, so it cannot tell which files the"
                " commit holds: stage them in a call of their own first, then commit."
            ]
    if PUSH.search(visible):
        entries, messages = push_entries(root)
        for short, message in messages:
            problems += message_problems(f"Commit {short}", message)
        found, noted = tree_findings(root, entries)
        problems += [problem for problem in found if problem not in problems]
        notes += [note for note in noted if note not in notes]
        message = commit_message(command, visible, root) or ""
        problems += red_runs.problems(root, PUSH.findall(visible), message)
    blocks = (
        [rules.COMMIT_RULES, rules.LRM_RULES] + notes
        if COMMIT.search(visible) or PUSH.search(visible)
        else []
    )
    return problems, blocks, scoped


def issue_blocks(data: rules.Event, command: str) -> list[str]:
    blocks = []
    for verb, arguments in GH_ISSUE.findall(outside_heredocs(command)):
        if verb == "close":
            blocks.append(rules.CLOSE_RULES)
        elif verb == "view":
            number = re.search(r"\b(\d+)\b", arguments)
            if number and rules.first_time(data, f"issue-{number.group(1)}"):
                blocks.append(rules.ISSUE_RULES)
        else:
            blocks += [rules.ISSUE_RULES, rules.LRM_RULES]
    return list(dict.fromkeys(blocks))


def touch_blocks(data: rules.Event, command: str) -> list[str]:
    paths = set(TOUCHED.findall(command)) if WRITE_HINT.search(command) else set()
    for target in REDIRECT.findall(command):
        paths.update(TOUCHED.findall(" " + target))
    blocks = []
    for path in sorted(paths):
        if rules.first_time(data, "file-" + path):
            blocks.append(rules.TEST_RULES if path.startswith("test/src/") else rules.SRC_RULES)
    return list(dict.fromkeys(blocks))


def text_scope_paths(command: str) -> list[str]:
    hinted = WRITE_HINT.search(command) or DELETE_HINT.search(command)
    paths = set(SCOPED.findall(command)) if hinted else set()
    for target in REDIRECT.findall(command):
        paths.update(SCOPED.findall(" " + target))
    return sorted(paths)


def option_widths(word: str, valued: str) -> tuple[int, ...]:
    if not word.startswith("-") or word == "--" or word.startswith("--") and "=" in word:
        return (1,)
    if word.startswith("--"):
        return (1, 2)
    at = next((at for at, letter in enumerate(word) if letter in valued), None)
    return (2,) if at == len(word) - 1 else (1,)


def program_starts(args: Sequence[str], valued: str) -> list[int]:
    waiting = {0}
    starts: set[int] = set()
    while waiting:
        at = min(waiting)
        waiting.remove(at)
        if at < len(args) and (args[at].startswith("-") or ASSIGNMENT.match(args[at])):
            waiting |= {at + width for width in option_widths(args[at], valued)}
        else:
            starts.add(min(at, len(args)))
    return sorted(starts)


def program_readings(args: Sequence[Token]) -> list[Sequence[Token]]:
    while args and (args[0] in shell_reader.KEYWORDS or ASSIGNMENT.match(args[0])):
        args = args[1:]
    name = os.path.basename(args[0]) if args else ""
    if name not in RUNNERS:
        return [args]
    valued, positional = RUNNERS[name]
    readings: list[Sequence[Token]] = []
    for start in program_starts(args[1:], valued):
        if name == "env" and any(SPLIT_OPTION.match(word) for word in args[1:1 + start]):
            readings.append([Token(UNKNOWN)])
        else:
            readings += program_readings(args[1 + start + positional:])
    return readings


def changes_folder(args: Sequence[Token], readings: Iterable[Sequence[Token]]) -> bool:
    return any(FOLDER_OPTION.match(word) for word in args[:len(args) - min(map(len, readings))])


def folder_targets(
    words: Sequence[Token], variables: shell_variables.Variables
) -> set[Path | str | None]:
    name = os.path.basename(words[0])
    rest = [word for word in words[1:] if word == "-" or not word.startswith("-")]
    if name == "cd" and not rest:
        return {Path.home()}
    if name == "popd" or not rest or rest[0] == BACK or rest[0].startswith("+"):
        return {BACK}
    return {folder_named(text, rest[0].quoted) for text in variables.expanded(rest[0])}


def folder_named(text: str, quoted: bool) -> Path | None:
    if not text and not quoted:
        return Path.home()
    return None if "$" in text else Path(text).expanduser()


def moved(cwd: Path | None, target: Path | None) -> Path | None:
    if target is not None and (target.is_absolute() or cwd is not None):
        return Path(os.path.normpath((cwd or Path("/")) / target))
    return None


@dataclasses.dataclass(frozen=True)
class Running:
    cwds: set[Path | None]
    inputs: Sequence[tuple[Token, Token]] = ()


class Shell:

    def __init__(
        self,
        cwds: Iterable[Path | None],
        seen: Iterable[Path | None],
        root: Path,
        variables: shell_variables.Variables,
    ) -> None:
        self.root = root
        self.variables = variables
        self.states = {(cwd, "any") for cwd in cwds}
        self.seen = set(seen)
        self.groups: list[tuple[set[State], set[Path | None]]] = []
        self.operator = ";"
        self.command = Running(set())

    def inside(self) -> Shell:
        return Shell({cwd for cwd, _ in self.running()}, self.seen, self.root, self.variables)

    def running(self) -> set[State]:
        return {state for state in self.states if state[1] != GATES.get(self.operator)}

    def follow(self, token: str) -> None:
        if token == "(":
            running = self.running()
            self.groups.append((self.states - running, {cwd for cwd, _ in running}))
            self.states, self.operator = running, ";"
        elif token == ")" and self.groups:
            skipped, cwds = self.groups.pop()
            statuses = {status for _, status in self.states}
            self.states = skipped | {(cwd, status) for cwd in cwds for status in statuses}
        elif token != ")":
            self.operator = token

    def step(
        self, words: Sequence[Token], inputs: Sequence[tuple[Token, Token]], negated: bool
    ) -> None:
        running = self.running()
        cwds = {cwd for cwd, _ in running}
        self.command = Running(cwds, inputs)
        name = os.path.basename(words[0]) if words else ""
        after: set[State] = {(cwd, "any") for cwd in cwds}
        if name in SHELL_CHANGES and cwds:
            after.add((None, "any"))
        if name in FOLDER_CHANGES:
            targets = folder_targets(words, self.variables)
            landed = {
                moved(cwd, target)
                for target in targets
                if not isinstance(target, str)
                for cwd in cwds
            }
            landed |= self.seen if BACK in targets else set()
            after = {(cwd, "fail") for cwd in cwds} | {(cwd, "ok") for cwd in landed if cwds}
        if negated:
            after = {(cwd, "any") for cwd, _ in after}
        self.states = (self.states - running) | after
        self.seen |= {cwd for cwd, _ in after}

    def read(self, name: str) -> list[str] | None:
        files = []
        for cwd in self.command.cwds:
            if cwd is None and not Path(name).expanduser().is_absolute():
                return None
            files.append((cwd or self.root) / Path(name).expanduser())
        texts = [path.read_text(errors="replace") for path in files if path.is_file()]
        return texts or None

    def stdin_texts(self) -> Texts:
        return [self.fed(operator, word) for operator, word in self.command.inputs]

    def fed(self, operator: str, word: Token) -> list[str] | None:
        if operator in shell_reader.HEREDOCS:
            return None if word.nested or word.body is None else [word.body]
        if operator == "<<<":
            return None if "$" in word else [word]
        return self.read(word)

    def scoped(self, written: Iterable[str]) -> set[str]:
        found: set[str] = set()
        for path in filter(None, written):
            if path == UNREAD_PATCH:
                found.add(path)
                continue
            for text, cwd in itertools.product(self.variables.expanded(path), self.command.cwds):
                place = self.scoped_text(path, text, cwd)
                if place is not None:
                    found.add(place)
        return found

    def scoped_text(self, path: str, text: str, cwd: Path | None) -> str | None:
        if "$" in text:
            return path + UNNAMED if may_reach_scope(text, cwd, self.root) else None
        if cwd is None and not Path(text).expanduser().is_absolute():
            return path + UNRESOLVED
        return scope_path(text, cwd or self.root, self.root)


def path_suffixes(name: str) -> list[str]:
    parts = Path(name).parts
    return [name] + ["/".join(parts[index:]) for index in range(1, len(parts))]


def patch_names(read: Read, sources: Sequence[str], stdin_texts: Callable[[], Texts]) -> list[str]:
    parts = [read(source) for source in sources] if sources else stdin_texts()
    texts = [text for part in parts for text in part or ()]
    if not parts or None in parts:
        return [UNREAD_PATCH]
    names = {
        name
        for text in texts
        for match in PATCH_HEADER.finditer(text)
        for name in match.groups()
        if name
    }
    names.discard("/dev/null")
    return [suffix for name in sorted(names) for suffix in path_suffixes(name)]


def under(folder: str, paths: Iterable[str]) -> list[str]:
    return [path if path == UNREAD_PATCH else os.path.join(folder, path) for path in paths]


def git_patch_destinations(
    sub: str, args: Sequence[str], read: Read, stdin_texts: Callable[[], Texts]
) -> list[str]:
    options = {word.partition("=")[0] for word in args if word.startswith("-")}
    if options & GIT_LOOKS and "--apply" not in options:
        return []
    if sub == "am" and options & AM_RESUMES:
        return [UNREAD_PATCH]
    directory = next(
        (word.partition("=")[2] for word in args if word.startswith("--directory=")), ""
    )
    return under(
        directory,
        patch_names(read, [word for word in args if not word.startswith("-")], stdin_texts),
    )


def git_destinations(rest: Sequence[str], shell: Shell) -> list[str]:
    folder = ""
    while len(rest) > 1 and rest[0] in ("-C", "-c"):
        folder = os.path.join(folder, rest[1]) if rest[0] == "-C" else folder
        rest = rest[2:]
    words = [word for word in rest if not word.startswith("-")]
    if not words or words[0] not in GIT_WHOLE_PATH | GIT_PATCHES:
        return []
    if words[0] in GIT_WHOLE_PATH:
        return under(folder, words[1:])
    after = rest[rest.index(words[0]) + 1:]

    def read(name: str) -> list[str] | None:
        return shell.read(os.path.join(folder, name))

    return under(folder, git_patch_destinations(words[0], after, read, shell.stdin_texts))


def patch_options(rest: Iterable[str]) -> tuple[dict[str, str], list[str], set[str]]:
    values: dict[str, str] = {}
    positional: list[str] = []
    flags: set[str] = set()
    stream = iter(rest)
    for word in stream:
        name, equals, value = word.partition("=")
        if word in PATCH_VALUES:
            values[PATCH_VALUES[word]] = next(stream, "")
        elif equals and name in PATCH_VALUES:
            values[PATCH_VALUES[name]] = value
        elif not word.startswith("--") and word[:2] in PATCH_VALUES and len(word) > 2:
            values[PATCH_VALUES[word[:2]]] = word[2:]
        elif word.startswith("-"):
            flags.add(word)
        else:
            positional.append(word)
    return values, positional, flags


def patch_destinations(rest: Iterable[str], shell: Shell) -> list[str]:
    values, positional, flags = patch_options(rest)
    if flags & PATCH_LOOKS:
        return []
    directory = values.get("directory", "")
    sources = [values["input"]] if "input" in values else positional[1:2]
    names = patch_names(
        lambda name: shell.read(os.path.join(directory, name)), sources, shell.stdin_texts
    )
    return under(
        directory,
        positional[:1] + [values[key] for key in ("output", "reject") if key in values] + names,
    )


def sed_destinations(rest: Sequence[str]) -> list[str]:
    if not any(SED_IN_PLACE.match(word) for word in rest):
        return []
    files: list[str] = []
    scripted, stream = False, iter(rest)
    for word in stream:
        if word in SED_SCRIPTS:
            next(stream, None)
            scripted = True
        elif word.startswith(("-e", "-f", "--expression=", "--file=")):
            scripted = True
        elif word and not word.startswith("-"):
            files.append(word)
    return files if scripted else files[1:]


def cp_destinations(rest: Sequence[str]) -> list[str]:
    for index, word in enumerate(rest):
        if word == "-t" and index + 1 < len(rest):
            return [rest[index + 1]]
        if word.startswith("--target-directory="):
            return [word.split("=", 1)[1]]
    paths = [word for word in rest if not word.startswith("-")]
    return paths[-1:] if len(paths) > 1 else []


def destinations(words: Sequence[str], shell: Shell) -> list[str]:
    if not words:
        return []
    name, rest = os.path.basename(words[0]), words[1:]
    if name in OPAQUE or "$" in words[0]:
        return [UNKNOWN]
    if name in CONTAINERS:
        return [UNKNOWN for word in rest if os.path.basename(word) in WRITERS]
    if name in WHOLE_PATH or name == "clang-format" and "-i" in rest:
        return [word for word in rest if not word.startswith("-")]
    if name in ("git", "patch"):
        return git_destinations(rest, shell) if name == "git" else patch_destinations(rest, shell)
    finders = {"cp": cp_destinations, "sed": sed_destinations}
    return finders[name](rest) if name in finders else []


def scope_path(path: str, cwd: Path, root: Path) -> str | None:
    if not path:
        return None
    full = Path(os.path.normpath(cwd / Path(path).expanduser()))
    try:
        parts = full.relative_to(Path(os.path.normpath(root))).parts
    except ValueError:
        return None
    joined = "/".join(parts) + "/"
    if parts and any(
        joined.startswith(scope) or scope.startswith(joined) for scope in citations.CHANGE_SCOPE
    ):
        return joined[:-1]
    return None


def may_reach_scope(text: str, cwd: Path | None, root: Path) -> bool:
    known, _, rest = text.partition("$")
    folder, slash, start = known.rpartition("/")
    parent = Path(folder + slash).expanduser()
    if not known or ".." in rest.split("/") or cwd is None and not parent.is_absolute():
        return True
    reached = os.path.join(os.path.normpath((cwd or root) / parent), start)
    scopes = [f"{root}/{scope}" for scope in citations.CHANGE_SCOPE]
    return any(scope.startswith(reached) or reached.startswith(scope) for scope in scopes)


def writes(shell: Shell, tokens: Iterable[Token]) -> Iterator[tuple[Shell, Sequence[str]]]:
    for item in shell_reader.items(tokens):
        if isinstance(item, str):
            shell.follow(item)
        elif item:
            for inner in [tokens for word in item for tokens in word.nested]:
                yield from writes(shell.inside(), inner)
            args, targets, inputs = shell_reader.split_redirects(item)
            readings = program_readings(args)
            shell.step(readings[0], inputs, "!" in args)
            yield shell, targets
            if changes_folder(args, readings):
                shell.command = dataclasses.replace(
                    shell.command, cwds={None for _ in shell.command.cwds}
                )
            yield shell, [path for words in readings for path in destinations(words, shell)]


def written_scope_paths(command: str, cwd: Path, root: Path) -> list[str]:
    reader, guessed = shell_reader.Reader(command), False
    try:
        reader.tokens()
    except ValueError:
        guessed = True
    start = Path(os.path.normpath(cwd))
    found: set[str] = set()
    variables = shell_variables.Variables(reader.outer)
    for shell, written in writes(
        Shell({start}, {start}, Path(os.path.normpath(root)), variables), reader.outer
    ):
        guessed = guessed or any(
            "$" in text for path in written for text in variables.expanded(path)
        )
        found |= shell.scoped([path for path in written if path != UNKNOWN])
    return sorted(
        found | set(text_scope_paths(command)) if guessed else found,
        key=lambda path: (len(path), path),
    )


def write_problems(data: rules.Event, command: str) -> list[str]:
    root = rules.project_dir(data)
    written = written_scope_paths(command, Path(data.get("cwd") or root), root)
    if not written:
        return []
    more = f" and {len(written) - SHOWN_PATHS} more" if len(written) > SHOWN_PATHS else ""
    shown = ", ".join(written[:SHOWN_PATHS]) + more
    if all(path.endswith((UNRESOLVED, UNNAMED)) for path in written) and citations.change_problems(
        data, "This command"
    ):
        return [
            f"This command writes {shown}, which may be one of deltahdl's source files."
            f" {WRITE_IT_OUT}"
        ]
    return citations.change_problems(data, f"This command, which writes {shown},")


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    command = (data.get("tool_input") or {}).get("command") or ""
    root = rules.project_dir(data)
    problems = short_sha_problems(command) + local_build_problems(command)
    problems += tidy_problems(command)
    problems += filing.problems(root, command)
    found, blocks, scoped = change_findings(data, command, root)
    problems += found + write_problems(data, command)
    problems = list(dict.fromkeys(problems))
    blocks += issue_blocks(data, command) + touch_blocks(data, command)
    if problems:
        rules.deny(problems, blocks)
        return
    if scoped:
        citations.clear_work(data)
    if blocks:
        rules.emit_context("PreToolUse", blocks)


if __name__ == "__main__":
    main()
