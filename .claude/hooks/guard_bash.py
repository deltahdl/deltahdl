import os
import re
import shlex
import shutil
import subprocess
from collections.abc import Iterable, Iterator, Sequence
from pathlib import Path

import citations
import comments
import commit_files
import commit_makers
import git_paths
import decisions
import local_builds
import local_checks
import mechanical
import push_runs
import red_runs
import rules
import run_texts
import script_files
import shell_looks
import shell_reader
import shell_steps
import shell_variables
import written_files
from shell_reader import Token
from shell_steps import Shell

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
IN_CONTAINER = ("docker", "run", "--rm", "--interactive", "deltahdl-tools")
COMMAND_START = r"(?:^|[;&|(`]|\b(?:do|then|else)\s)\s*"
CALLS = {
    name: re.compile(
        rf"(?:{COMMAND_START}|['\"]\s*)git\s+(?:-[Cc]\s+\S+\s+)*{name}\b([^;&|\n]*)", re.M
    )
    for name in ("commit", "push")
}
MAKES = re.compile(r"\bgit\b[\s\S]*\b(?:commit|push)\b")
REPEATS = re.compile(
    rf"{COMMAND_START}(?:(?:for|function|select|until|while)\b|[\w-]+\s*\(\s*\))", re.M
)
GH_ISSUE = re.compile(
    r"(?:\S*/)?gh (?:-\S+ (?:[^-\s]\S* )?)*issue (?:create|edit|view|close|reopen|comment)\b"
)
HEREDOC_START = re.compile(r"(?<!<)<<-?(?!<)\s*(['\"]?)([A-Za-z_]\w*)\1")
SHELLS = {"bash", "dash", "eval", "ksh", "sh", "zsh"}
RUNS_NONE = shell_looks.LOOKS | {
    "[", "[[", "case", "eval", "for", "gh", "printf", "select", "test"
}
WRITE_IT_OUT = (
    "Write the path out in full, or in a variable that this command sets to one plain value, so"
    " that the hook can tell which file it is. If it is a source file, show the clauses the change"
    " is held against and declare them with python3 .claude/scripts/lrm.py work first."
)
SHOWN_PATHS = 6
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


def decision_problems(data: rules.Event, command: str) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    if broken:
        return decisions.unread_problems(command)
    expanded = shell_variables.Variables(tokens).expanded
    return decisions.problems(data, command, shell_steps.program_calls(tokens), expanded)


def build_problems(command: str) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    if broken:
        return local_builds.problems(outside_heredocs(command), None, None)
    filled, words = shell_variables.Variables(tokens).filled, shell_steps.program_words(tokens)
    return local_builds.problems(outside_heredocs(command), words, filled)


def inner_problems(command: str, cwd: Path, root: Path) -> list[str]:
    tokens, _ = shell_reader.attempt(command)
    problems: list[str] = []
    for at, words in run_texts.every_run(Shell.first(tokens, cwd, root), tokens):
        problems += local_builds.problems("", [words], at.variables.filled)
        problems += local_checks.problems("", [words])
    return problems


def local_check_problems(command: str) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    words = None if broken else shell_steps.program_words(tokens)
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


def formatter() -> list[str]:
    if shutil.which("clang-format"):
        return ["clang-format"]
    return [*IN_CONTAINER, "clang-format"] if shutil.which("docker") else []


def format_problems(root: Path, path: str, content: str) -> list[str]:
    if not path.startswith(SIZED_SCOPE) or not path.endswith(SIZED_SUFFIXES):
        return []
    program = formatter()
    if not program:
        return [
            f"{path} cannot be checked for format: neither clang-format nor docker is on the PATH;"
            " start Docker Desktop, then commit."
        ]
    result = subprocess.run(
        [*program, "--style=google", f"--assume-filename={path}"],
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
    return any(citations.reaches(path) for path, _, _, _ in entries)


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
    unstaged = sorted(filter(citations.reaches, commit.taken))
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
    pushes: list[str], said: str, root: Path
) -> tuple[list[str], list[str]]:
    problems: list[str] = []
    entries, messages = push_entries(root)
    for short, message in messages:
        problems += message_problems(f"Commit {short}", message)
    found, notes = tree_findings(root, entries)
    held = push_runs.problems(root, red_runs.every_tip(root, pushes))
    held += red_runs.problems(root, pushes, said)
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
        found, noted = push_findings(pushes, said, root)
        problems += [problem for problem in found if problem not in problems]
        notes += [note for note in noted if note not in notes]
    if commits or pushes:
        notes = rules.once(data, [rules.COMMIT_RULES]) + notes
    return problems, notes, scoped


def issue_blocks(data: rules.Event, command: str) -> list[str]:
    tokens, _ = shell_reader.attempt(command)
    if any(GH_ISSUE.match(" ".join(words)) for words in shell_steps.program_words(tokens)):
        return rules.once(data, [rules.ISSUE_RULES, rules.CLOSE_RULES, rules.LRM_RULES])
    return []


def program_name(word: Token, at: Shell) -> str:
    text = at.variables.filled(word)
    return os.path.basename(word if " " in text else text)


def named_at(words: Iterable[Token], at: Shell, programs: set[str]) -> list[int]:
    names = [program_name(word, at) for word in words]
    if not names or names[0] in RUNS_NONE - programs:
        return []
    found = [place for place, name in enumerate(names) if name in programs][:1]
    return [0, *found] if shell_steps.UNKNOWN in names[0] else found


def runs(
    readings: Iterable[Sequence[Token]], at: Shell, programs: set[str]
) -> Iterator[tuple[str, Sequence[Token]]]:
    found = [(starts, words) for words in readings if (starts := named_at(words, at, programs))]
    for starts, words in sorted(found, key=lambda each: each[0][-1])[:1]:
        program = program_name(words[0], at)
        for start in starts:
            yield program if start or shell_steps.UNKNOWN in program else "", words[start:]


def before(texts: Sequence[str], word: Token) -> tuple[str, ...]:
    return (*texts[:-1], texts[-1][:word.span[0]])


def git_call(
    runner: str, words: Sequence[Token], at: Shell, texts: Sequence[str]
) -> Iterator[commit_files.GitCall]:
    filled = at.variables.filled
    given, rest = git_paths.parts(words[1:])
    folders = [folder for place in git_paths.places(at, given) for folder in place.folders()]
    if rest:
        name, inputs = program_name(rest[0], at), at.command.inputs
        yield commit_files.GitCall(
            name, rest[1:], frozenset(folders), inputs, filled, texts, runner
        )
        ways = at.variables.ways(rest[1:])
        told = [filled(each) for way in ways for each in commit_makers.executed(name, way)]
        for script in dict.fromkeys(told):
            around = (*before(texts, words[0]), script)
            yield from git_calls_in(*run_texts.started(script, at, None), around, f"git {name}")


def handed(words: Sequence[Token], at: Shell, piped: Iterable[str]) -> list[str]:
    name, *given = map(at.variables.filled, words)
    sure = run_texts.handed_on(words, at)
    may_be = [" ".join(given)] if name == "eval" else [*given, *piped]
    told = [text for text in may_be if text in sure or len(text.split()) > 1]
    return told + [text for text in sure if text not in may_be]


def scripted(
    words: Sequence[Token], at: Shell, texts: Sequence[str], by: str
) -> Iterator[commit_files.GitCall]:
    typed = [(text, None) for text in run_texts.python_runs(words, at)]
    for text, file in [*typed, *run_texts.in_files(words, at)]:
        around = (*before(texts, words[0]), text)
        sure = MAKES.search(file.text if file else texts[-1])
        python = file is None or text != file.text
        name = program_name(words[0], at)
        named = file.program if file and shell_steps.UNKNOWN in name else name
        runner = by or (named if python else "")
        for call in git_calls_in(*run_texts.started(text, at, file), around, runner):
            if sure or "$" not in call.name:
                yield call


def may_run_git(words: Sequence[Token], at: Shell, texts: Sequence[str]) -> bool:
    return at.variables.handed or any(
        named_at(reading, at, {"git", *SHELLS}) or any(scripted(reading, at, texts, ""))
        for written in at.variables.written_out(words)
        for reading in shell_steps.program_readings(written)
    )


def git_calls_in(
    shell: Shell, tokens: Iterable[Token], texts: Sequence[str], by: str
) -> Iterator[commit_files.GitCall]:
    piped: list[str] = []
    for at, targets, readings in shell_steps.steps(shell, tokens):
        script_files.keep(targets, readings, at)
        if at is shell and at.operator not in shell_looks.PIPES:
            piped = []
        for runner, words in runs(readings, at, {"git"}):
            if may_run_git(words, at, texts):
                yield from git_call(by or runner, words, at, texts)
        for runner, words in runs(readings, at, SHELLS):
            for inner in handed(words, at, piped):
                around = (*before(texts, words[0]), inner)
                yield from git_calls_in(*run_texts.started(inner, at, None), around, by or runner)
        for words in readings if shell_steps.UNKNOWN not in by else ():
            yield from scripted(words, at, texts, by)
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
    return commit_files.read(order, root, written_files.written_scope_paths(command, cwd, root))


def write_problems(data: rules.Event, command: str) -> list[str]:
    root = rules.project_dir(data)
    written = written_files.written_scope_paths(command, Path(data.get("cwd") or root), root)
    if not written:
        return []
    more = f" and {len(written) - SHOWN_PATHS} more" if len(written) > SHOWN_PATHS else ""
    shown = ", ".join(written[:SHOWN_PATHS]) + more
    unsure = all(path.endswith(commit_files.UNSURE) for path in written)
    if unsure and citations.change_problems(data, "This command"):
        return [
            f"This command writes {shown}, which may be one of deltahdl's source files."
            f" {WRITE_IT_OUT}"
        ]
    return citations.change_problems(data, f"This command, which writes {shown},")


def main() -> None:
    data = rules.read_input()
    command = (data.get("tool_input") or {}).get("command") or ""
    if rules.from_agent(data):
        looks_only = data.get("agent_type") in rules.LOOKERS
        written = [] if looks_only else write_problems(data, command)
        if written:
            rules.deny(written, [])
        return
    root = rules.project_dir(data)
    problems = short_sha_problems(command) + build_problems(command)
    problems += local_check_problems(command)
    problems += inner_problems(command, Path(data.get("cwd") or root), root)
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
