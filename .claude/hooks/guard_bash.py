import dataclasses
import itertools
import os
import re
import shlex
import shutil
import subprocess
from collections.abc import Callable, Iterable, Iterator, Sequence
from pathlib import Path
from typing import Self

import autopilot
import citations
import comments
import commit_files
import commit_makers
import decisions
import local_builds
import local_checks
import mechanical
import push_runs
import red_runs
import rules
import shell_looks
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
CALLS = {
    name: re.compile(
        rf"(?:{COMMAND_START}|['\"]\s*)git\s+(?:-[Cc]\s+\S+\s+)*{name}\b([^;&|\n]*)", re.M
    )
    for name in ("commit", "push")
}
REPEATS = re.compile(
    rf"{COMMAND_START}(?:(?:for|function|select|until|while)\b|[\w-]+\s*\(\s*\))", re.M
)
GH_ISSUE = re.compile(
    r"(?:\S*/)?gh (?:-\S+ (?:[^-\s]\S* )?)*issue (?:create|edit|view|close|reopen|comment)\b"
)
HEREDOC_START = re.compile(r"(?<!<)<<-?(?!<)\s*(['\"]?)([A-Za-z_]\w*)\1")
WRITE_HINT = re.compile(
    r"open\([^)]*[\"'][wa]b?\+?[\"']|\bsed\s+-i|clang-format\s[^|;&\n]*-i\b|\btee\s|\bcp\s|\bmv\s"
    r"|\bgit\s+(?:checkout|restore|apply|update-index)\b|\bpatch\s"
)
REDIRECT = re.compile(r">>?\s*[\"']?([^\s\"';&|]+)")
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
SHELLS = {"bash", "dash", "eval", "ksh", "sh", "zsh"}
RUNS_NONE = shell_looks.LOOKS | {
    "[", "[[", "case", "eval", "for", "gh", "printf", "select", "test"
}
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
PATCH_NAME = r'(?:"(?:[^"\\\n]|\\.)*"|\S+)'
PATCH_HEADER = re.compile(
    rf"^(?:diff --git (?:({PATCH_NAME}) ({PATCH_NAME})|(?:\S*?/)??(.+) (?:\S*?/)??\3)"
    r"|(?:rename|copy) (?:from|to) (.+)"
    rf"|(?:---|\+\+\+|\*\*\*|Index:) (?:([^\t\n]+)\t.*|(({PATCH_NAME}).*)))$",
    re.M,
)
GIT_PATCHES = {"apply", "am"}
GIT_HELP = {"--help", "-h"}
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
REMOVED_TEST = re.compile(r"^-\s*TEST(?:_F|_P)?\(\s*(\w+)\s*,\s*(\w+)", re.M)
ADDED_TEST = re.compile(r"^\+\s*TEST(?:_F|_P)?\(\s*(\w+)\s*,\s*(\w+)", re.M)
ADDED_DISABLED = re.compile(r"^\+.*\b(DISABLED_\w+)", re.M)
SIZED_SCOPE = ("src/", "test/", "lib/cpp/")
SIZED_SUFFIXES = (".cpp", ".h")
SIZE_EXEMPT = {"src/simulator/vpi_user.h"}
LINE_LIMIT = 1000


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


def program_calls(tokens: Iterable[Token]) -> Iterator[decisions.Call]:
    for item in shell_reader.items(tokens):
        if isinstance(item, str) or not item:
            continue
        for inner in [tokens for word in item for tokens in word.nested]:
            yield from program_calls(inner)
        args, targets, inputs = shell_reader.split_redirects(item)
        for words in program_readings(args):
            yield words, targets, inputs


def program_words(tokens: Iterable[Token]) -> Iterator[Sequence[Token]]:
    return (words for words, _, _ in program_calls(tokens))


def decision_problems(data: rules.Event, command: str) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    if broken:
        return decisions.unread_problems(command)
    expanded = shell_variables.Variables(tokens).expanded
    return decisions.problems(data, command, program_calls(tokens), expanded)


def build_problems(command: str) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    if broken:
        return local_builds.problems(outside_heredocs(command), None, None)
    filled = shell_variables.Variables(tokens).filled
    return local_builds.problems(outside_heredocs(command), program_words(tokens), filled)


def local_check_problems(command: str) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    words = None if broken else program_words(tokens)
    return local_checks.problems(outside_heredocs(command), words)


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


def push_entries(root: Path) -> tuple[list[citations.Entry], list[list[str]]]:
    base = "@{u}" if rules.git_says(root, "rev-parse", "--verify", "-q", "@{u}") else "origin/main"
    span = f"{base}..HEAD"
    entries: list[citations.Entry] = []
    for path in rules.git_names(root, "diff", "--name-only", "--diff-filter=ACMR", span):
        diff = rules.git(root, "diff", "-U0", span, "--", rules.literal(path))
        content, added = rules.git(root, "show", f"HEAD:{path}"), commit_files.parse_added(diff)
        entries.append((path, content, added, diff))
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


def tests_named(pattern: re.Pattern[str], diff: str) -> set[str]:
    return {".".join(pair) for pair in pattern.findall(diff)}


def test_notes(path: str, diff: str, added: set[str]) -> list[str]:
    if not path.startswith("test/") or not diff:
        return []
    notes = []
    removed = tests_named(REMOVED_TEST, diff) - added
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
    listed = list(entries)
    kept = [diff for path, _, _, diff in listed if path.startswith("test/")]
    tests = {test for diff in kept for test in tests_named(ADDED_TEST, diff)}
    for path, content, added, diff in listed:
        notes += test_notes(path, diff, tests)
        if content is None:
            continue
        problems += size_problems(path, content)
        problems += comments.problems(path, content, added)
        problems += format_problems(root, path, content)
    return problems, notes


def touches_scope(entries: Iterable[citations.Entry]) -> bool:
    return any(path.startswith(citations.CHANGE_SCOPE) for path, _, _, _ in entries)


def scope_commit_problems(
    data: rules.Event, commit: commit_files.Commit, root: Path
) -> list[str]:
    problems = citations.change_problems(data, "The commit")
    if citations.none_reason(data) is not None:
        problems += no_clause_problems(commit, root)
    if commit.unread:
        return problems + [
            "The commit changes deltahdl, and its message could not be read, as when the same"
            " command may write the file it comes from: pass it with -F - and a heredoc."
        ]
    message = "\n\n".join(commit.messages)
    return problems + citations.uncited_work_problems(data, "The commit message", message)


def no_clause_problems(commit: commit_files.Commit, root: Path) -> list[str]:
    unstaged = sorted(path for path in commit.taken if path.startswith(citations.CHANGE_SCOPE))
    if unstaged:
        return [
            f"The commit adds {', '.join(unstaged[:SHOWN_PATHS])} as it runs, so the no-clause"
            " check cannot read them: stage them first, then commit."
        ]
    changes = commit_files.staged(root, commit)
    found = list(dict.fromkeys(mechanical.staged_problems(root, changes)))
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
    data: rules.Event, commit: commit_files.Commit, root: Path
) -> tuple[list[str], list[str], bool]:
    problems: list[str] = []
    entries = commit_files.entries(root, commit)
    scoped = touches_scope(entries)
    for message in commit.messages:
        problems += message_problems("The commit message", message)
        problems += citations.text_problems(data, "The commit message", message) if scoped else []
    found, notes = tree_findings(root, entries)
    problems += found + citations.diff_problems(data, entries)
    problems += scope_commit_problems(data, commit, root) if scoped else []
    return problems, notes, scoped


def push_findings(
    data: rules.Event, pushes: list[str], said: str, root: Path
) -> tuple[list[str], list[str]]:
    problems: list[str] = []
    entries, messages = push_entries(root)
    for short, message in messages:
        problems += message_problems(f"Commit {short}", message)
    found, notes = tree_findings(root, entries)
    sent = (root, pushes, said, autopilot.skipped_in(data))
    held = red_runs.problems(*sent)
    held = push_runs.problems(root, red_runs.every_tip(root, pushes)) + held
    notes += [] if held else red_runs.short_of_the_aim(*sent)
    return problems + found + held, notes


def change_findings(
    data: rules.Event, command: str, root: Path
) -> tuple[list[str], list[str], bool]:
    problems: list[str] = []
    notes: list[str] = []
    said, scoped = "", False
    commits, pushes = called(data, "commit"), called(data, "push")
    if commits:
        try:
            commit = read_commit(data, command, root)
        except commit_files.Unread as error:
            problems = [str(error)]
        else:
            said = "\n\n".join(commit.messages)
            problems, notes, scoped = commit_findings(data, commit, root)
    if pushes:
        found, noted = push_findings(data, pushes, said, root)
        problems += [problem for problem in found if problem not in problems]
        notes += [note for note in noted if note not in notes]
    if commits or pushes:
        notes = rules.once(data, [rules.COMMIT_RULES]) + notes
    return problems, notes, scoped


def issue_blocks(data: rules.Event, command: str) -> list[str]:
    tokens, _ = shell_reader.attempt(command)
    if any(GH_ISSUE.match(" ".join(words)) for words in program_words(tokens)):
        return rules.once(data, [rules.ISSUE_RULES, rules.CLOSE_RULES, rules.LRM_RULES])
    return []


def text_scope_paths(command: str) -> list[str]:
    text = shell_looks.beside_looks(command)
    hinted = WRITE_HINT.search(text) or DELETE_HINT.search(text)
    paths = set(SCOPED.findall(text)) if hinted else set()
    for target in REDIRECT.findall(text):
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

    @classmethod
    def first(cls, tokens: Iterable[Token], cwd: Path, root: Path) -> Self:
        start = Path(os.path.normpath(cwd))
        given = shell_variables.Variables(tokens)
        return cls({start}, {start}, Path(os.path.normpath(root)), given)

    def inside(self) -> Self:
        cwds = {cwd for cwd, _ in self.running()}
        return type(self)(cwds, self.seen, self.root, self.variables)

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
            after = self.after_move(words, cwds)
        if negated:
            after = {(cwd, "any") for cwd, _ in after}
        self.states = (self.states - running) | after
        self.seen |= {cwd for cwd, _ in after}

    def after_move(self, words: Sequence[Token], cwds: set[Path | None]) -> set[State]:
        targets = folder_targets(words, self.variables)
        landed = {
            moved(cwd, target)
            for target in targets
            if not isinstance(target, str)
            for cwd in cwds
        }
        landed |= self.seen if BACK in targets else set()
        return {(cwd, "fail") for cwd in cwds} | {(cwd, "ok") for cwd in landed if cwds}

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


def unquoted(name: str) -> str:
    if not name.startswith('"'):
        return name
    escaped = name[1:-1].encode().decode("unicode_escape", "replace")
    return escaped.encode("latin-1", "replace").decode(errors="replace")


def patch_names(read: Read, sources: Sequence[str], stdin_texts: Callable[[], Texts]) -> list[str]:
    parts = [read(source) for source in sources] if sources else stdin_texts()
    texts = [text for part in parts for text in part or ()]
    if not parts or None in parts:
        return [UNREAD_PATCH]
    names = {
        unquoted(name)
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
    if not GIT_HELP.isdisjoint(args[:1]):
        return []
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
    folders, rest = commit_files.git_parts(rest)
    folder = os.path.join("", *folders)
    words = [word for word in rest if not word.startswith("-")]
    if not words or words[0] not in GIT_WHOLE_PATH | GIT_PATCHES:
        return []
    after = rest[rest.index(words[0]) + 1:]
    if shell_looks.git_leaves_files(words[0], after, shell.variables.filled):
        return []
    if words[0] in GIT_WHOLE_PATH:
        return under(folder, words[1:])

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


def steps(
    shell: Shell, tokens: Iterable[Token]
) -> Iterator[tuple[Shell, Sequence[Token], Sequence[Sequence[Token]]]]:
    for item in shell_reader.items(tokens):
        if isinstance(item, str):
            shell.follow(item)
        elif item:
            for inner in [tokens for word in item for tokens in word.nested]:
                yield from steps(shell.inside(), inner)
            args, targets, inputs = shell_reader.split_redirects(item)
            readings = program_readings(args)
            shell.step(readings[0], inputs, "!" in args)
            yield shell, targets, []
            if changes_folder(args, readings):
                shell.command = dataclasses.replace(
                    shell.command, cwds={None for _ in shell.command.cwds}
                )
            yield shell, [], readings


def writes(shell: Shell, tokens: Iterable[Token]) -> Iterator[tuple[Shell, Sequence[str]]]:
    for at, targets, readings in steps(shell, tokens):
        yield at, [*targets, *(path for words in readings for path in destinations(words, at))]


def written_scope_paths(command: str, cwd: Path, root: Path) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    guessed = bool(broken)
    found: set[str] = set()
    for shell, written in writes(Shell.first(tokens, cwd, root), tokens):
        guessed = guessed or any(
            "$" in text for path in written for text in shell.variables.expanded(path)
        )
        found |= shell.scoped([path for path in written if path != UNKNOWN])
    return sorted(
        found | set(text_scope_paths(command)) if guessed else found,
        key=lambda path: (len(path), path),
    )


def program_name(word: Token, at: Shell) -> str:
    text = at.variables.filled(word)
    return os.path.basename(word if " " in text else text)


def named_at(words: Iterable[Token], at: Shell, programs: set[str]) -> list[int]:
    names = [program_name(word, at) for word in words]
    if not names or names[0] in RUNS_NONE - programs:
        return []
    found = [place for place, name in enumerate(names) if name in programs][:1]
    return [0, *found] if UNKNOWN in names[0] else found


def runs(
    readings: Iterable[Sequence[Token]], at: Shell, programs: set[str]
) -> Iterator[tuple[str, Sequence[Token]]]:
    found = [(starts, words) for words in readings if (starts := named_at(words, at, programs))]
    for starts, words in sorted(found, key=lambda each: each[0][-1])[:1]:
        program = program_name(words[0], at)
        for start in starts:
            yield program if start or UNKNOWN in program else "", words[start:]


def before(texts: Sequence[str], word: Token) -> tuple[str, ...]:
    return (*texts[:-1], texts[-1][:word.span[0]])


def git_call(
    runner: str, words: Sequence[Token], at: Shell, texts: Sequence[str]
) -> Iterator[commit_files.GitCall]:
    filled, places = at.variables.filled, at.command.cwds
    folders, rest = commit_files.git_parts(words[1:])
    for folder in folders:
        places = {moved(place, folder_named(filled(folder), True)) for place in places}
    if rest:
        name, inputs = program_name(rest[0], at), at.command.inputs
        yield commit_files.GitCall(
            name, rest[1:], frozenset(places), inputs, filled, texts, runner
        )
        for script in map(filled, commit_makers.executed(name, rest[1:])):
            around = (*before(texts, words[0]), script)
            yield from git_calls_in(*started(script, at), around, f"git {name}")


def handed(words: Iterable[Token], at: Shell, piped: Iterable[str]) -> list[str]:
    name, *given = map(at.variables.filled, words)
    return [" ".join(given)] if name == "eval" else [*given, *piped]


def started(text: str, at: Shell) -> tuple[Shell, list[Token]]:
    tokens, _ = shell_reader.attempt(text)
    variables = shell_variables.Variables(tokens)
    return Shell(at.command.cwds, at.seen, at.root, variables), tokens


def git_calls_in(
    shell: Shell, tokens: Iterable[Token], texts: Sequence[str], by: str
) -> Iterator[commit_files.GitCall]:
    piped: list[str] = []
    for at, _, readings in steps(shell, tokens):
        if at is shell and at.operator not in shell_looks.PIPES:
            piped = []
        if readings:
            piped += [each for given in at.stdin_texts() for each in given or ()]
        for runner, words in runs(readings, at, {"git"}):
            yield from git_call(by or runner, words, at, texts)
        for runner, words in runs(readings, at, SHELLS):
            for inner in handed(words, at, piped):
                around = (*before(texts, words[0]), inner)
                yield from git_calls_in(*started(inner, at), around, by or runner)
        piped += [" ".join(map(at.variables.filled, words[1:])) for words in readings[:1]]


def git_calls(command: str, cwd: Path, root: Path) -> Iterator[commit_files.GitCall]:
    tokens, _ = shell_reader.attempt(command)
    return git_calls_in(Shell.first(tokens, cwd, root), tokens, (command,), "")


def called(data: rules.Event, name: str) -> list[str]:
    command, root = (data.get("tool_input") or {}).get("command") or "", rules.project_dir(data)
    calls = git_calls(command, Path(data.get("cwd") or root), root)
    found = [shlex.join(map(call.filled, call.words)) for call in calls if call.may_be(name)]
    return found + CALLS[name].findall(shell_looks.beside_looks(outside_heredocs(command)))


def read_commit(data: rules.Event, command: str, root: Path) -> commit_files.Commit:
    broken = shell_reader.attempt(command)[1]
    if broken:
        raise commit_files.Unread(f"where the words of this command end, as {broken}")
    cwd = Path(data.get("cwd") or root)
    calls = list(git_calls(command, cwd, root))
    texts = {text for call in calls for text in call.texts}
    run_again = any(REPEATS.search(outside_heredocs(text)) for text in texts)
    order = [*calls, *calls] if run_again else calls
    return commit_files.read(order, root, written_scope_paths(command, cwd, root))


def write_problems(data: rules.Event, command: str) -> list[str]:
    root = rules.project_dir(data)
    written = written_scope_paths(command, Path(data.get("cwd") or root), root)
    if not written:
        return []
    more = f" and {len(written) - SHOWN_PATHS} more" if len(written) > SHOWN_PATHS else ""
    shown = ", ".join(written[:SHOWN_PATHS]) + more
    unsure = all(path.endswith((UNRESOLVED, UNNAMED)) for path in written)
    if unsure and citations.change_problems(data, "This command"):
        return [
            f"This command writes {shown}, which may be one of deltahdl's source files."
            f" {WRITE_IT_OUT}"
        ]
    held = [] if unsure else red_runs.batch_problems(root, autopilot.skipped_in(data))
    return citations.change_problems(data, f"This command, which writes {shown},") + held


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    command = (data.get("tool_input") or {}).get("command") or ""
    root = rules.project_dir(data)
    problems = short_sha_problems(command) + build_problems(command)
    problems += local_check_problems(command)
    problems += commit_makers.problems(
        git_calls(command, Path(data.get("cwd") or root), root), root
    )
    found, blocks, scoped = change_findings(data, command, root)
    problems += found + write_problems(data, command)
    undecided = decision_problems(data, command)
    problems = list(dict.fromkeys(problems + undecided))
    blocks += [rules.DECISION_RULES] if undecided else []
    blocks += issue_blocks(data, command)
    if problems:
        rules.deny(problems, blocks)
        return
    if scoped:
        citations.clear_work(data)
    if blocks:
        rules.emit_context("PreToolUse", blocks)


if __name__ == "__main__":
    main()
