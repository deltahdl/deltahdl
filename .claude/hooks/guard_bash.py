import json
import os
import re
import shlex
import shutil
import subprocess
from pathlib import Path

import citations
import comments
import mechanical
import rules

CLOSING = re.compile(r"(?i)\b(fix(?:e[sd])?|close[sd]?|resolve[sd]?)\b:?\s+(?:[\w.-]+/[\w.-]+)?#(\d+)")
ISSUE_NUMBER = re.compile(r"(?<![\w&])#\d+\b")
REFS_LINE = re.compile(r"^Refs\b.*$", re.M)
REFS_EXACT = re.compile(r"^Refs #\d+$")
SHORT_SHA = (
    re.compile(r"--commit[= ]\s*[\"']?([0-9a-fA-F]{6,39})(?![0-9a-zA-Z])"),
    re.compile(r"head_sha=([0-9a-fA-F]{6,39})(?![0-9a-zA-Z])"),
    re.compile(r"\bgh\s+run\s+list\b[^;&|\n]*?\s-c\s+[\"']?([0-9a-fA-F]{6,39})(?![0-9a-zA-Z])"),
)
COMMAND_START = r"(?:^|[;&|(`]|\b(?:do|then|else)\s)\s*"
GIT = COMMAND_START + r"git\s+(?:-[Cc]\s+\S+\s+)*"
COMMIT = re.compile(GIT + r"commit\b", re.M)
PUSH = re.compile(GIT + r"push\b", re.M)
ADD = re.compile(GIT + r"add\s+([^;&|\n<>]+)", re.M)
GH_ISSUE = re.compile(COMMAND_START + r"gh\s+issue\s+(create|edit|view|close|reopen|comment)\b([^;&|\n]*)", re.M)
TEXT_OPTIONS = {"--body": "body", "-b": "body", "--title": "title", "-t": "title", "--comment": "comment", "-c": "comment"}
FILE_OPTIONS = {"--body-file", "-F"}
CONTROL = {";", "&&", "||", "|", "&", "<<", "<<-", "(", ")"}
HEREDOC_BODY = re.compile(r"<<-?\s*(['\"]?)(\w+)\1[^\n]*\n(.*?)\n\2[ \t]*(?:\n|$)", re.S)
HEREDOC_START = re.compile(r"(?<!<)<<-?(?!<)\s*(['\"]?)([A-Za-z_]\w*)\1")
HEREDOC = re.compile(r"\bcommit\b[^\n]*?-F\s*-[^\n]*?<<-?\s*(['\"]?)(\w+)\1[^\n]*\n(.*?)\n\2[ \t]*(?:\n|$)", re.S)
MESSAGE_ARG = re.compile(r"\s-m\s*(\"(?:\\.|[^\"\\])*\"|'[^']*')")
MESSAGE_FILE = re.compile(r"\s-F\s*(?!-\s)([^\s;&|]+)")
WRITE_HINT = re.compile(
    r"open\([^)]*[\"'][wa]b?\+?[\"']|\bsed\s+-i|clang-format\s[^|;&\n]*-i\b|\btee\s|\bcp\s|\bmv\s"
    r"|\bgit\s+(?:checkout|restore|apply|update-index)\b|\bpatch\s"
)
REDIRECT = re.compile(r">>?\s*[\"']?([^\s\"';&|]+)")
TOUCHED = re.compile(r"(?:^|[\s\"'=/])((?:src|test)/[\w./+-]+\.\w+)")
DELETE_HINT = re.compile(r"\brm\s|\bgit\s+rm\b|\bunlink\b")
SCOPED = re.compile(r"(?:^|[\s\"'=/:])((?:src|test|lib)/[\w./+-]+\.\w+)")
SCOPE_ROOTS = ("src", "test", "lib")
OPAQUE = {"python", "python3", "perl", "ruby", "node", "sh", "bash", "zsh", "awk", "gawk", "xargs", "find", "eval",
          "source", "."}
FOLDER_CHANGES = {"cd", "pushd", "popd"}
SHELL_CHANGES = {"source", ".", "eval"}
BACK = "-"
GATES = {"&&": "fail", "||": "ok"}
UNREAD_PATCH = "the files of a patch the hook cannot read"
UNRESOLVED = " (from a folder the hook cannot resolve)"
SHOWN_PATHS = 6
PATCH_HEADER = re.compile(r"^(?:diff --git (\S+) (\S+)|(?:---|\+\+\+) (\S+)|(?:rename|copy) (?:from|to) (.+))$", re.M)
GIT_PATCHES = {"apply", "am"}
GIT_LOOKS = {"--check", "--stat", "--numstat", "--summary", "--show-current-patch"}
AM_RESUMES = {"--continue", "--skip", "--abort", "--quit", "--resolved", "-r", "--retry"}
PATCH_LOOKS = {"--dry-run", "-C", "--check"}
PATCH_VALUES = {"-p": "strip", "-i": "input", "-o": "output", "-d": "directory", "-r": "reject", "--strip": "strip",
                "--input": "input", "--output": "output", "--directory": "directory", "--reject-file": "reject",
                "-B": "prefix", "-D": "define", "-F": "fuzz", "-V": "version", "-Y": "basename", "-z": "suffix",
                "-g": "get", "-x": "debug"}
OPAQUE_TEXT = ("$(", "`", ">(", "<(")
WRAPPERS = {"env", "sudo", "command", "time", "nohup", "nice", "exec", "builtin"}
KEYWORDS = {"{", "}", "!", "if", "then", "else", "elif", "do", "while", "until"}
SEPARATORS = {";", "&&", "||", "|", "&", "(", ")", "|&", ";;", ";&", ";;&"}
REDIRECTS = {">", ">>", "&>", "&>>", ">|"}
INPUTS = {"<", "<<", "<<-", "<<<"}
ASSIGNMENT = re.compile(r"^\w+=")
FD_DUP = re.compile(r"\d*>&(?:\d+|-)")
FD_NUMBER = re.compile(r"(^|\s)\d+(?=>)")
SED_IN_PLACE = re.compile(r"^-(?:i|-in-place|[a-zA-Z]*i)")
SED_SCRIPTS = {"-e", "-f", "--expression", "--file"}
WHOLE_PATH = {"mv", "tee", "rm", "unlink"}
GIT_WHOLE_PATH = {"mv", "rm", "checkout", "restore", "update-index"}
HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", re.M)
REMOVED_TEST = re.compile(r"^-\s*TEST(?:_F|_P)?\(\s*(\w+)\s*,\s*(\w+)", re.M)
ADDED_TEST = re.compile(r"^\+\s*TEST(?:_F|_P)?\(\s*(\w+)\s*,\s*(\w+)", re.M)
ADDED_DISABLED = re.compile(r"^\+.*\b(DISABLED_\w+)", re.M)
COMMENT_SCOPE = ("src/", "test/", "lib/", "scripts/", "etc/", ".github/actions/")
COMMENT_FILES = {"CMakeLists.txt", ".github/workflows/deltahdl.yml"}
COMMENT_EXEMPT = {"vpi_user.h", "sv_vpi_user.h", "vpi_compatibility.h", "svdpi.h", "svdpi_src.h", "svdpi_sv31a.h"}
COMMENT_EXEMPT_PATHS = {"test/src/e2e/source_text_comments_only.sv"}
SIZED_SCOPE = ("src/", "test/", "lib/cpp/")
SIZED_SUFFIXES = (".cpp", ".h")
SIZE_EXEMPT = {"src/simulator/vpi_user.h"}
LINE_LIMIT = 1000
TAKEOVER_LABEL = "assert-coverage"
GH_API = re.compile(COMMAND_START + r"gh\s+api\b([^;&|\n]*)", re.M)
API_ISSUES = re.compile(r"(?:^|[\s\"'/])repos/[^\s/\"']+/[^\s/\"']+/issues/?(?=[\s\"'?]|$)")
API_WRITE = re.compile(r"(?:^|\s)(?:-f|-F|--field|--raw-field|--input|-X\s*POST|--method[=\s]*POST)(?=\s|=|$)", re.I)
API_CREATE_MUTATION = re.compile(r"\bcreateIssue\b")
CREATE_ANYWHERE = re.compile(r"\bgh\b[\"',\s]+issue[\"',\s]+create\b")
API_ANYWHERE = re.compile(r"\bgh\b[\"',\s]+api\b")
RUNNER = re.compile(
    r"(?:^|[;&|(`\s])(?:env|sudo|command|time|nohup|nice|exec|builtin|xargs|python3?|perl|ruby|node|sh|bash|zsh|"
    r"eval|source)\b"
)
NAMED_FILE = re.compile(r"[\w./-]+\.(?:cpp|h|py|yml|yaml|sv|svh|v|txt|md|json|cmake)\b")
SHOWN_TAKEOVERS = 8


def parse_added(diff):
    added = set()
    for found in HUNK.finditer(diff or ""):
        start = int(found.group(1))
        count = int(found.group(2) or "1")
        added.update(range(start, start + count))
    return added


def unquote(argument):
    if argument.startswith('"'):
        return argument[1:-1].replace('\\"', '"').replace("\\\\", "\\")
    return argument[1:-1]


def outside_heredocs(command):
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


def commit_message(command, visible, root):
    start = COMMIT.search(visible).start()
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


def message_problems(label, message):
    problems = []
    for found in CLOSING.finditer(message):
        problems.append(
            f"{label}: '{found.group(0).strip()}' closes issue #{found.group(2)} by keyword when it lands; "
            f"name it on a line 'Refs #{found.group(2)}' and word the message so that no #N follows fix, close or resolve."
        )
    refs = [line.strip() for line in REFS_LINE.findall(message)]
    for line in refs:
        if not REFS_EXACT.match(line):
            problems.append(f"{label}: '{line}' is not of the form 'Refs #N' alone on its line.")
    if ISSUE_NUMBER.search(message) and not any(REFS_EXACT.match(line) for line in refs):
        problems.append(f"{label}: it names an issue but has no line 'Refs #N'.")
    return problems


def short_sha_problems(command):
    if "gh " not in command and "api.github.com" not in command:
        return []
    problems = []
    for pattern in SHORT_SHA:
        for found in pattern.finditer(command):
            problems.append(
                f"'{found.group(1)}' is a short SHA: gh run list --commit and the runs API match only the full "
                "40-character SHA, so pass \"$(git rev-parse HEAD)\" or another full SHA from git rev-parse."
            )
    return problems


def status_paths(root, argument):
    listing = rules.git(root, "status", "--porcelain", "--untracked-files=all", "--", argument)
    return {line[3:].split(" -> ")[-1].strip('"') for line in listing.splitlines() if len(line) > 3}


class UnreadAdd(ValueError):
    pass


def added_paths(command, root):
    paths = set()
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


def worktree_entry(root, path):
    full = root / path
    content = full.read_text(errors="replace") if full.is_file() else None
    if content is None:
        return (path, None, set(), "")
    if rules.git(root, "ls-files", "--error-unmatch", "--", path, no=1) is None:
        diff = "".join("+" + line + "\n" for line in content.splitlines())
        return (path, content, set(range(1, content.count("\n") + 2)), diff)
    diff = rules.git(root, "diff", "-U0", "HEAD", "--", path)
    return (path, content, parse_added(diff), diff)


def commit_entries(command, root):
    staged = set(rules.git(root, "diff", "--cached", "--name-only", "--diff-filter=ACMR").splitlines())
    adding = added_paths(command, root)
    entries = []
    for path in sorted(staged | adding):
        if path in adding:
            entries.append(worktree_entry(root, path))
            continue
        diff = rules.git(root, "diff", "-U0", "--cached", "--", path)
        entries.append((path, rules.git(root, "show", f":{path}"), parse_added(diff), diff))
    return entries


def push_entries(root):
    base = "@{u}" if rules.git(root, "rev-parse", "--verify", "-q", "@{u}", no=1) is not None else "origin/main"
    span = f"{base}..HEAD"
    entries = []
    for path in rules.git(root, "diff", "--name-only", "--diff-filter=ACMR", span).splitlines():
        diff = rules.git(root, "diff", "-U0", span, "--", path)
        entries.append((path, rules.git(root, "show", f"HEAD:{path}"), parse_added(diff), diff))
    log = rules.git(root, "log", "--format=%h%x00%B%x1e", span)
    messages = [record.strip("\n").split("\x00", 1) for record in log.split("\x1e") if "\x00" in record]
    return entries, messages


def size_problems(path, content):
    if not path.startswith(SIZED_SCOPE) or not path.endswith(SIZED_SUFFIXES) or path in SIZE_EXEMPT:
        return []
    count = content.count("\n")
    if count <= LINE_LIMIT:
        return []
    return [f"{path} has {count} lines, over the limit of {LINE_LIMIT}; split it into lettered files before adding to it."]


def comment_problems(path, content, added):
    in_scope = path.startswith(COMMENT_SCOPE) or path in COMMENT_FILES
    if not in_scope or Path(path).name in COMMENT_EXEMPT or path in COMMENT_EXEMPT_PATHS:
        return []
    try:
        found = sorted(comments.comment_lines(path, content) & added)
    except comments.Unreadable as error:
        return [f"{path} cannot be read for comments ({error}); fix it so that it parses, then commit."]
    if not found:
        return []
    shown = ", ".join(str(number) for number in found[:10])
    return [f"{path}: the change adds comments on line(s) {shown}; assert-no-comments fails on any comment."]


def format_problems(root, path, content):
    if not path.startswith(SIZED_SCOPE) or not path.endswith(SIZED_SUFFIXES):
        return []
    binary = shutil.which("clang-format")
    if binary is None:
        return [f"{path} cannot be checked for format: clang-format is not on the PATH; install it, then commit."]
    result = subprocess.run(
        [binary, "--style=google", f"--assume-filename={path}"],
        input=content, capture_output=True, text=True, errors="replace", cwd=root, check=False,
    )
    if result.returncode != 0:
        return [f"{path} cannot be checked for format: clang-format exited with status {result.returncode}: "
                f"{result.stderr.strip()[:300]}"]
    if result.stdout == content:
        return []
    return [f"{path} is not formatted: run clang-format --style=google -i on it."]


def test_notes(path, diff):
    if not path.startswith("test/") or not diff:
        return []
    notes = []
    removed = {".".join(pair) for pair in REMOVED_TEST.findall(diff)} - {".".join(pair) for pair in ADDED_TEST.findall(diff)}
    if removed:
        notes.append(
            f"{path} loses test(s) {', '.join(sorted(removed))}: the commit says what each asserted, "
            "what the standard requires and which remaining test shows each of its correct cases."
        )
    disabled = sorted(set(ADDED_DISABLED.findall(diff)))
    if disabled:
        notes.append(f"{path} adds {', '.join(disabled)}: a disabled test passes by never running; say why in the commit.")
    return notes


def tree_findings(root, entries):
    problems, notes = [], []
    for path, content, added, diff in entries:
        if content is None:
            continue
        problems += size_problems(path, content)
        problems += comment_problems(path, content, added)
        problems += format_problems(root, path, content)
        notes += test_notes(path, diff)
    return problems, notes


def touches_scope(entries):
    return any(path.startswith(citations.CHANGE_SCOPE) for path, _, _, _ in entries)


def scope_commit_problems(data, message, entries, visible, root):
    if not touches_scope(entries):
        return []
    problems = citations.change_problems(data, "The commit")
    if citations.none_reason(data) is not None:
        problems += no_clause_problems(visible, root)
    if message is None:
        return problems + ["The commit changes deltahdl, and its message could not be read: pass it with -F - and a heredoc."]
    return problems + citations.uncited_work_problems(data, "The commit message", message)


def no_clause_problems(visible, root):
    unstaged = sorted(path for path in added_paths(visible, root) if path.startswith(citations.CHANGE_SCOPE))
    if unstaged:
        return [
            f"The commit adds {', '.join(unstaged[:SHOWN_PATHS])} as it runs, so the no-clause check cannot read "
            "them: stage them first, then commit."
        ]
    found = mechanical.staged_problems(root)
    if not found:
        return []
    shown = "; ".join(found[:SHOWN_PATHS])
    more = f"; and {len(found) - SHOWN_PATHS} more" if len(found) > SHOWN_PATHS else ""
    return [
        "The commit is declared with lrm.py work --none, but not every difference in it is mechanical: "
        f"{shown}{more}. Declare the clauses this change rests on instead, or take the other changes out."
    ]


def commit_findings(data, command, visible, root):
    problems = []
    message = commit_message(command, visible, root)
    entries = commit_entries(visible, root)
    if message is not None:
        problems += message_problems("The commit message", message)
        if any(path.startswith(citations.MESSAGE_SCOPE) for path, _, _, _ in entries):
            problems += citations.text_problems(data, "The commit message", message, normative=True)
            problems += citations.behaviour_problems("The commit message", message)
    found, notes = tree_findings(root, entries)
    problems += found + citations.diff_problems(data, entries)
    problems += scope_commit_problems(data, message, entries, visible, root)
    return problems, notes, touches_scope(entries)


def change_findings(data, command, root):
    problems, notes, scoped = [], [], False
    visible = outside_heredocs(command)
    if COMMIT.search(visible):
        try:
            problems, notes, scoped = commit_findings(data, command, visible, root)
        except UnreadAdd as error:
            problems = [f"The hook cannot split the arguments of {error}, so it cannot tell which files the commit "
                        "holds: stage them in a call of their own first, then commit."]
    if PUSH.search(visible):
        entries, messages = push_entries(root)
        for short, message in messages:
            problems += message_problems(f"Commit {short}", message)
        found, noted = tree_findings(root, entries)
        problems += [problem for problem in found if problem not in problems]
        notes += [note for note in noted if note not in notes]
    blocks = [rules.COMMIT_RULES, rules.LRM_RULES] + notes if COMMIT.search(visible) or PUSH.search(visible) else []
    return problems, blocks, scoped


def prior_writes(command, start, cwd, root):
    prefix = command[:start]
    shell = Shell(prefix, cwd, root)
    if any(mark in HEREDOC_BODY.sub(unexpanded, prefix) for mark in OPAQUE_TEXT):
        return shell, None
    try:
        tokens = shell_tokens(prefix)
    except ValueError:
        return shell, None
    written = set()
    for found in segments(shell, tokens):
        resolved = None if found is None or any("$" in path for path in found) else shell.resolved(found)
        if resolved is None:
            return shell, None
        written |= resolved
    return shell, written


def body_file_text(value, shell, written):
    if "$" in value:
        return "", (f"The issue body file {value} holds a shell variable, which the hook cannot expand to read the "
                    "file; spell the path out, one gh call per file.")
    cwds = {cwd for cwd, _ in shell.running()}
    target = Path(value).expanduser()
    if not target.is_absolute() and (len(cwds) != 1 or None in cwds):
        return "", (f"The issue body file {value} is a relative path and the folder this gh command runs in is not "
                    "certain; pass an absolute path.")
    path = Path(os.path.normpath(target if target.is_absolute() else next(iter(cwds)) / target))
    if written is None:
        return "", (f"An earlier command in this call is one the hook cannot read, so it may write {value} after the "
                    "hook has read it; write the body file in a call of its own first.")
    if any(path == place or place in path.parents for place in written):
        return "", (f"This call writes {value} before gh reads it, but the hook reads it before the call runs; write "
                    "the body file in a call of its own first.")
    if not path.is_file():
        return "", f"The issue body file {value} does not exist yet; write it in a call of its own first."
    return path.read_text(errors="replace"), None


def option_texts(command, start, tokens, stop, prior):
    texts, problems = [], []
    for position, token in enumerate(tokens):
        name, _, inline = token.partition("=") if token.startswith("--") else (token, "", "")
        value = inline or (tokens[position + 1] if position + 1 < len(tokens) else "")
        if name in TEXT_OPTIONS:
            texts.append((TEXT_OPTIONS[name], value))
        elif name in FILE_OPTIONS and value == "-" and stop in ("<<", "<<-"):
            found = HEREDOC_BODY.search(command, start)
            texts.append(("body", found.group(3) if found else ""))
        elif name in FILE_OPTIONS and value == "-":
            problems.append("The issue body comes from standard input, which the hook cannot read; pass it in a heredoc "
                            "on the gh command or with --body-file.")
        elif name in FILE_OPTIONS and value:
            text, problem = body_file_text(value, *prior)
            texts.append(("body", text))
            problems += [problem] if problem else []
    return texts, problems


def open_takeovers(root):
    listing = subprocess.run(
        ["gh", "issue", "list", "--label", TAKEOVER_LABEL, "--state", "open", "--limit", "1000",
         "--json", "number,title"],
        cwd=root, capture_output=True, text=True, check=False,
    )
    if listing.returncode != 0:
        return None, f"gh exited with status {listing.returncode}: {listing.stderr.strip()[:300]}"
    try:
        return sorted(json.loads(listing.stdout), key=lambda issue: issue["number"]), None
    except ValueError as error:
        return None, f"gh printed what is not JSON ({error}): {listing.stdout[:200]!r}"


def names_file(title, names):
    return any(re.search(r"(?<![\w.-])" + re.escape(name) + r"(?![\w.-])", title) for name in names)


def takeover_problems(root, texts):
    issues, failure = open_takeovers(root)
    if failure is not None:
        return [f"The hook could not list the open {TAKEOVER_LABEL} issues with gh ({failure}), so it cannot tell "
                "whether one must take this problem over; run the command again once gh works."]
    if not issues:
        return []
    names = {Path(name).name for _, text in texts for name in NAMED_FILE.findall(text)}
    matching = [issue for issue in issues if names_file(issue["title"], names)]
    shown = (matching or issues)[:SHOWN_TAKEOVERS]
    listed = "; ".join(f"#{issue['number']} {issue['title']}" for issue in shown)
    which = "Those whose titles name a file this issue names" if matching else "The oldest of them"
    return [
        f"{len(issues)} open issues carry the {TAKEOVER_LABEL} label. That job is deprecated, and a new problem "
        f"takes one of its issues over in place of a fresh issue, preferring one that names the same source file "
        f"(.claude/memories/assert-coverage-is-deprecated.md). {which}: {listed}. Give one a new title, body and "
        f"labels with gh issue edit N --title ... --body-file ... --remove-label {TAKEOVER_LABEL} --add-label ...; "
        f"no issue is created while one of them is open."
    ]


def creates_issue(command):
    visible = outside_heredocs(command)
    wrapped = RUNNER.search(visible)
    if wrapped and CREATE_ANYWHERE.search(command):
        return not any(verb == "create" for verb, _ in GH_ISSUE.findall(visible))
    calls = GH_API.findall(visible) + ([command] if wrapped and API_ANYWHERE.search(command) else [])
    return any((API_ISSUES.search(call) and API_WRITE.search(call)) or API_CREATE_MUTATION.search(command)
               for call in calls)


def create_problems(command, root):
    return takeover_problems(root, [("body", command)]) if creates_issue(command) else []


def issue_create_problems(data, command, root):
    problems = []
    visible = outside_heredocs(command)
    for found in GH_ISSUE.finditer(visible):
        if found.group(1) != "create":
            continue
        start = visible.find("gh", found.start())
        lexer = shlex.shlex(command[start:], posix=True, punctuation_chars=";&|<>()")
        lexer.whitespace_split = True
        tokens, stop = [], ""
        try:
            for token in lexer:
                if token in CONTROL:
                    stop = token
                    break
                tokens.append(token)
        except ValueError:
            problems.append("The gh issue command could not be read for its text; write the body to a file and pass --body-file.")
            continue
        prior = prior_writes(command, start, Path(data.get("cwd") or root), root)
        texts, unread = option_texts(command, start, tokens, stop, prior)
        problems += unread + takeover_problems(root, texts)
    return problems


def issue_blocks(data, command):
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


def touch_blocks(data, command):
    paths = set(TOUCHED.findall(command)) if WRITE_HINT.search(command) else set()
    for target in REDIRECT.findall(command):
        paths.update(TOUCHED.findall(" " + target))
    blocks = []
    for path in sorted(paths):
        if rules.first_time(data, "file-" + path):
            blocks.append(rules.TEST_RULES if path.startswith("test/") else rules.SRC_RULES)
    return list(dict.fromkeys(blocks))


def text_scope_paths(command):
    hinted = WRITE_HINT.search(command) or DELETE_HINT.search(command)
    paths = set(SCOPED.findall(command)) if hinted else set()
    for target in REDIRECT.findall(command):
        paths.update(SCOPED.findall(" " + target))
    return sorted(paths)


def shell_tokens(command):
    text = HEREDOC_BODY.sub(lambda match: match.group(0).split("\n", 1)[0] + "\n", command)
    text = FD_NUMBER.sub(r"\1", FD_DUP.sub(" ", text.replace("\\\n", " "))).replace("\n", " ; ")
    lexer = shlex.shlex(text, posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    return list(lexer)


def shell_items(tokens):
    current = []
    for token in tokens:
        if token in SEPARATORS:
            yield current
            yield token
            current = []
        else:
            current.append(token)
    yield current


def split_redirects(tokens):
    args, targets, inputs = [], [], []
    stream = iter(tokens)
    for token in stream:
        if token in REDIRECTS:
            targets.append(next(stream, ""))
        elif token in INPUTS:
            inputs.append((token, next(stream, "")))
        else:
            args.append(token)
    return args, targets, inputs


def command_words(args):
    while args and (args[0] in KEYWORDS or ASSIGNMENT.match(args[0])):
        args = args[1:]
    while args and os.path.basename(args[0]) in WRAPPERS:
        args = args[1:]
        while args and (args[0].startswith("-") or ASSIGNMENT.match(args[0])):
            args = args[1:]
    return args


def folder_target(words):
    name = os.path.basename(words[0])
    rest = [word for word in words[1:] if word == "-" or not word.startswith("-")]
    if name == "cd" and not rest:
        return Path.home()
    if name == "popd" or not rest or rest[0] == BACK or rest[0].startswith("+"):
        return BACK
    return None if "$" in rest[0] else Path(rest[0]).expanduser()


def moved(cwd, target):
    if target is not None and (target.is_absolute() or cwd is not None):
        return Path(os.path.normpath((cwd or Path("/")) / target))
    return None


class Shell:
    def __init__(self, command, cwd, root):
        self.root = Path(os.path.normpath(root))
        self.states = {(Path(os.path.normpath(cwd)), "any")}
        self.seen = {cwd for cwd, _ in self.states}
        self.groups = []
        self.operator = ";"
        self.cwds = set()
        self.fed = []
        self.bodies = iter([match.group(3) for match in HEREDOC_BODY.finditer(command)])

    def running(self):
        return {state for state in self.states if state[1] != GATES.get(self.operator)}

    def follow(self, token):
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

    def step(self, words, inputs, negated):
        running = self.running()
        self.cwds = {cwd for cwd, _ in running}
        self.fed = [("text", next(self.bodies, None)) if operator in ("<<", "<<-") else
                    ("text" if operator == "<<<" else "file", word) for operator, word in inputs]
        name = os.path.basename(words[0]) if words else ""
        after = {(cwd, "any") for cwd in self.cwds}
        if name in SHELL_CHANGES and self.cwds:
            after.add((None, "any"))
        if name in FOLDER_CHANGES:
            target = folder_target(words)
            landed = self.seen if target == BACK else {moved(cwd, target) for cwd in self.cwds}
            after = {(cwd, "fail") for cwd in self.cwds} | {(cwd, "ok") for cwd in landed if self.cwds}
        if negated:
            after = {(cwd, "any") for cwd, _ in after}
        self.states = (self.states - running) | after
        self.seen |= {cwd for cwd, _ in after}

    def read(self, name):
        files = []
        for cwd in self.cwds:
            if cwd is None and not Path(name).expanduser().is_absolute():
                return None
            files.append((cwd or self.root) / Path(name).expanduser())
        texts = [path.read_text(errors="replace") for path in files if path.is_file()]
        return texts or None

    def stdin_texts(self):
        return [self.read(word) if kind == "file" else None if word is None else [word] for kind, word in self.fed]

    def scoped(self, written):
        found = set()
        for path in filter(None, written):
            if path == UNREAD_PATCH:
                found.add(path)
                continue
            for cwd in self.cwds:
                if cwd is None and not Path(path).expanduser().is_absolute():
                    found.add(path + UNRESOLVED)
                else:
                    found.add(scope_path(path, cwd or self.root, self.root))
        found.discard(None)
        return found

    def resolved(self, written):
        paths = set()
        for path in filter(None, written):
            for cwd in self.cwds:
                if path == UNREAD_PATCH or cwd is None and not Path(path).expanduser().is_absolute():
                    return None
                paths.add(Path(os.path.normpath((cwd or self.root) / Path(path).expanduser())))
        return paths


def path_suffixes(name):
    parts = Path(name).parts
    return [name] + ["/".join(parts[index:]) for index in range(1, len(parts))]


def patch_names(read, sources, stdin_texts):
    parts = [read(source) for source in sources] if sources else stdin_texts()
    if not parts or None in parts:
        return [UNREAD_PATCH]
    names = {name for texts in parts for text in texts for match in PATCH_HEADER.finditer(text) for name in match.groups()}
    names -= {None, "/dev/null"}
    return [suffix for name in sorted(names) for suffix in path_suffixes(name)]


def under(folder, paths):
    return [path if path == UNREAD_PATCH else os.path.join(folder, path) for path in paths]


def git_patch_destinations(sub, args, read, stdin_texts):
    options = {word.partition("=")[0] for word in args if word.startswith("-")}
    if options & GIT_LOOKS and "--apply" not in options:
        return []
    if sub == "am" and options & AM_RESUMES:
        return [UNREAD_PATCH]
    directory = next((word.partition("=")[2] for word in args if word.startswith("--directory=")), "")
    return under(directory, patch_names(read, [word for word in args if not word.startswith("-")], stdin_texts))


def git_destinations(rest, shell):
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

    def read(name):
        return shell.read(os.path.join(folder, name))

    return under(folder, git_patch_destinations(words[0], after, read, shell.stdin_texts))


def patch_options(rest):
    values, positional, flags = {}, [], set()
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


def patch_destinations(rest, shell):
    values, positional, flags = patch_options(rest)
    if flags & PATCH_LOOKS:
        return []
    directory = values.get("directory", "")
    sources = [values["input"]] if "input" in values else positional[1:2]
    names = patch_names(lambda name: shell.read(os.path.join(directory, name)), sources, shell.stdin_texts)
    return under(directory, positional[:1] + [values[key] for key in ("output", "reject") if key in values] + names)


def sed_destinations(rest):
    if not any(SED_IN_PLACE.match(word) for word in rest):
        return []
    files, scripted, stream = [], False, iter(rest)
    for word in stream:
        if word in SED_SCRIPTS:
            next(stream, None)
            scripted = True
        elif word.startswith(("-e", "-f", "--expression=", "--file=")):
            scripted = True
        elif word and not word.startswith("-"):
            files.append(word)
    return files if scripted else files[1:]


def cp_destinations(rest):
    for index, word in enumerate(rest):
        if word == "-t" and index + 1 < len(rest):
            return [rest[index + 1]]
        if word.startswith("--target-directory="):
            return [word.split("=", 1)[1]]
    paths = [word for word in rest if not word.startswith("-")]
    return paths[-1:] if len(paths) > 1 else []


def destinations(words, targets, shell):
    if not words:
        return targets
    name, rest = os.path.basename(words[0]), words[1:]
    paths = [word for word in rest if not word.startswith("-")]
    if name in OPAQUE:
        return None
    if name == "git":
        return targets + git_destinations(rest, shell)
    if name == "patch":
        return targets + patch_destinations(rest, shell)
    if name == "cp":
        return targets + cp_destinations(rest)
    if name in WHOLE_PATH:
        return targets + paths
    if name == "sed":
        return targets + sed_destinations(rest)
    return targets + paths if name == "clang-format" and "-i" in rest else targets


def scope_path(path, cwd, root):
    if not path:
        return None
    full = Path(os.path.normpath(cwd / Path(path).expanduser()))
    try:
        parts = full.relative_to(Path(os.path.normpath(root))).parts
    except ValueError:
        return None
    return "/".join(parts) if parts and parts[0] in SCOPE_ROOTS else None


def segments(shell, tokens):
    for item in shell_items(tokens):
        if isinstance(item, str):
            shell.follow(item)
        elif item:
            args, targets, inputs = split_redirects(item)
            words = command_words(args)
            shell.step(words, inputs, "!" in args)
            yield destinations(words, targets, shell)


def unexpanded(match):
    return match.group(0).split("\n", 1)[0] + "\n" if match.group(1) else match.group(0)


def written_scope_paths(command, cwd, root):
    if any(mark in HEREDOC_BODY.sub(unexpanded, command) for mark in OPAQUE_TEXT):
        return text_scope_paths(command)
    try:
        tokens = shell_tokens(command)
    except ValueError:
        return text_scope_paths(command)
    shell = Shell(command, cwd, root)
    found, guessed = set(), False
    for written in segments(shell, tokens):
        if written is None or any("$" in path for path in written):
            guessed = True
            written = [path for path in written or [] if "$" not in path]
        found |= shell.scoped(written)
    return sorted(found | set(text_scope_paths(command)) if guessed else found, key=lambda path: (len(path), path))


def write_problems(data, command):
    root = rules.project_dir(data)
    written = written_scope_paths(command, Path(data.get("cwd") or root), root)
    if not written:
        return []
    more = f" and {len(written) - SHOWN_PATHS} more" if len(written) > SHOWN_PATHS else ""
    return citations.change_problems(data, f"This command, which writes {', '.join(written[:SHOWN_PATHS])}{more},")


def main():
    data = rules.read_input()
    if rules.from_agent(data):
        return
    command = (data.get("tool_input") or {}).get("command") or ""
    root = rules.project_dir(data)
    problems = short_sha_problems(command)
    found, blocks, scoped = change_findings(data, command, root)
    problems += found + issue_create_problems(data, command, root) + write_problems(data, command)
    problems += create_problems(command, root)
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
