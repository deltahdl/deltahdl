import os
import re
import shlex
import shutil
import subprocess
from pathlib import Path

import citations
import comments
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
ISSUE_TEXT_VERBS = {"create", "edit", "comment"}
TEXT_OPTIONS = {"--body": "body", "-b": "body", "--title": "title", "-t": "title"}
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
          "source", ".", "cd", "pushd", "patch"}
OPAQUE_TEXT = ("$(", "`", ">(", "<(")
WRAPPERS = {"env", "sudo", "command", "time", "nohup", "nice", "exec", "builtin"}
KEYWORDS = {"{", "}", "!", "if", "then", "else", "elif", "do", "while", "until"}
SEPARATORS = {";", "&&", "||", "|", "&", "(", ")", "|&"}
REDIRECTS = {">", ">>", "&>", "&>>", ">|"}
INPUTS = {"<", "<<", "<<-", "<<<"}
ASSIGNMENT = re.compile(r"^\w+=")
FD_DUP = re.compile(r"\d*>&(?:\d+|-)")
FD_NUMBER = re.compile(r"(^|\s)\d+(?=>)")
SED_IN_PLACE = re.compile(r"^-(?:i|-in-place|[a-zA-Z]*i)")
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


def git(root, *args):
    result = subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True, errors="replace", check=False)
    return result.stdout if result.returncode == 0 else None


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
    listing = git(root, "status", "--porcelain", "--untracked-files=all", "--", argument) or ""
    return {line[3:].split(" -> ")[-1].strip('"') for line in listing.splitlines() if len(line) > 3}


def added_paths(command, root):
    paths = set()
    for found in ADD.finditer(command):
        try:
            arguments = shlex.split(found.group(1))
        except ValueError:
            continue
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
    if git(root, "ls-files", "--error-unmatch", "--", path) is None:
        diff = "".join("+" + line + "\n" for line in content.splitlines())
        return (path, content, set(range(1, content.count("\n") + 2)), diff)
    diff = git(root, "diff", "-U0", "HEAD", "--", path) or ""
    return (path, content, parse_added(diff), diff)


def commit_entries(command, root):
    staged = set((git(root, "diff", "--cached", "--name-only", "--diff-filter=ACMR") or "").splitlines())
    adding = added_paths(command, root)
    entries = []
    for path in sorted(staged | adding):
        if path in adding:
            entries.append(worktree_entry(root, path))
            continue
        diff = git(root, "diff", "-U0", "--cached", "--", path) or ""
        entries.append((path, git(root, "show", f":{path}"), parse_added(diff), diff))
    return entries


def push_entries(root):
    base = "@{u}" if git(root, "rev-parse", "--verify", "-q", "@{u}") else "origin/main"
    span = f"{base}..HEAD"
    entries = []
    for path in (git(root, "diff", "--name-only", "--diff-filter=ACMR", span) or "").splitlines():
        diff = git(root, "diff", "-U0", span, "--", path) or ""
        entries.append((path, git(root, "show", f"HEAD:{path}"), parse_added(diff), diff))
    log = git(root, "log", "--format=%h%x00%B%x1e", span) or ""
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
    found = sorted(comments.comment_lines(path, content) & added)
    if not found:
        return []
    shown = ", ".join(str(number) for number in found[:10])
    return [f"{path}: the change adds comments on line(s) {shown}; assert-no-comments fails on any comment."]


def format_problems(root, path, content):
    binary = shutil.which("clang-format")
    if binary is None or not path.startswith(SIZED_SCOPE) or not path.endswith(SIZED_SUFFIXES):
        return []
    result = subprocess.run(
        [binary, "--style=google", f"--assume-filename={path}"],
        input=content, capture_output=True, text=True, errors="replace", cwd=root, check=False,
    )
    if result.returncode != 0 or result.stdout == content:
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


def scope_commit_problems(data, message, entries):
    if not touches_scope(entries):
        return []
    problems = citations.change_problems(data, "The commit")
    if message is None:
        return problems + ["The commit changes deltahdl, and its message could not be read: pass it with -F - and a heredoc."]
    return problems + citations.uncited_work_problems(data, "The commit message", message)


def change_findings(data, command, root):
    problems, notes, scoped = [], [], False
    visible = outside_heredocs(command)
    if COMMIT.search(visible):
        message = commit_message(command, visible, root)
        if message is not None:
            problems += message_problems("The commit message", message)
            problems += citations.text_problems(data, "The commit message", message, normative=True)
            problems += citations.behaviour_problems("The commit message", message)
        entries = commit_entries(visible, root)
        found, noted = tree_findings(root, entries)
        problems += found + citations.diff_problems(data, entries)
        problems += scope_commit_problems(data, message, entries)
        scoped = touches_scope(entries)
        notes += noted
    if PUSH.search(visible):
        entries, messages = push_entries(root)
        for short, message in messages:
            problems += message_problems(f"Commit {short}", message)
        found, noted = tree_findings(root, entries)
        problems += [problem for problem in found if problem not in problems]
        notes += [note for note in noted if note not in notes]
    blocks = [rules.COMMIT_RULES, rules.LRM_RULES] + notes if COMMIT.search(visible) or PUSH.search(visible) else []
    return problems, blocks, scoped


def option_texts(command, start, tokens, root):
    texts = []
    for position, token in enumerate(tokens):
        name, _, inline = token.partition("=") if token.startswith("--") else (token, "", "")
        value = inline or (tokens[position + 1] if position + 1 < len(tokens) else "")
        if name in TEXT_OPTIONS:
            texts.append((TEXT_OPTIONS[name], value))
        elif name in FILE_OPTIONS and value == "-":
            found = HEREDOC_BODY.search(command, start)
            texts.append(("body", found.group(3) if found else ""))
        elif name in FILE_OPTIONS and value:
            path = Path(value) if Path(value).is_absolute() else root / value
            texts.append(("body", path.read_text(errors="replace") if path.is_file() else ""))
    return texts


def issue_text_problems(data, command, root):
    problems = []
    visible = outside_heredocs(command)
    for found in GH_ISSUE.finditer(visible):
        if found.group(1) not in ISSUE_TEXT_VERBS:
            continue
        start = visible.find("gh", found.start())
        lexer = shlex.shlex(command[start:], posix=True, punctuation_chars=";&|<>()")
        lexer.whitespace_split = True
        tokens = []
        try:
            for token in lexer:
                if token in CONTROL:
                    break
                tokens.append(token)
        except ValueError:
            problems.append("The gh issue command could not be read for its text; write the body to a file and pass --body-file.")
            continue
        for kind, text in option_texts(command, start, tokens, root):
            problems += citations.text_problems(data, f"The issue {kind}", text, normative=kind == "body")
            if kind in ("body", "comment"):
                problems += citations.behaviour_problems(f"The issue {kind}", text, issue=True)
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


def simple_commands(tokens):
    current = []
    for token in tokens:
        if token in SEPARATORS:
            yield current
            current = []
        else:
            current.append(token)
    yield current


def split_redirects(tokens):
    args, targets = [], []
    stream = iter(tokens)
    for token in stream:
        if token in REDIRECTS:
            targets.append(next(stream, ""))
        elif token in INPUTS:
            next(stream, None)
        else:
            args.append(token)
    return args, targets


def command_words(args):
    while args and (args[0] in KEYWORDS or ASSIGNMENT.match(args[0])):
        args = args[1:]
    while args and Path(args[0]).name in WRAPPERS:
        args = args[1:]
        while args and (args[0].startswith("-") or ASSIGNMENT.match(args[0])):
            args = args[1:]
    return args


def git_destinations(rest):
    if rest and rest[0] == "-C":
        return None
    while len(rest) > 1 and rest[0] == "-c":
        rest = rest[2:]
    words = [word for word in rest if not word.startswith("-")]
    if not words or words[0] not in GIT_WHOLE_PATH | {"apply"}:
        return []
    return None if words[0] == "apply" else words[1:]


def cp_destinations(rest):
    for index, word in enumerate(rest):
        if word == "-t" and index + 1 < len(rest):
            return [rest[index + 1]]
        if word.startswith("--target-directory="):
            return [word.split("=", 1)[1]]
    paths = [word for word in rest if not word.startswith("-")]
    return paths[-1:] if len(paths) > 1 else []


def destinations(tokens):
    args, targets = split_redirects(tokens)
    args = command_words(args)
    if not args:
        return targets
    name, rest = Path(args[0]).name, args[1:]
    paths = [word for word in rest if not word.startswith("-")]
    if name in OPAQUE:
        return None
    if name == "git":
        found = git_destinations(rest)
        return None if found is None else targets + found
    if name == "cp":
        return targets + cp_destinations(rest)
    if name in WHOLE_PATH:
        return targets + paths
    edits_in_place = (name == "sed" and any(SED_IN_PLACE.match(word) for word in rest)) or (
        name == "clang-format" and "-i" in rest
    )
    return targets + paths if edits_in_place else targets


def scope_path(path, cwd, root):
    if not path:
        return None
    full = Path(os.path.normpath(cwd / Path(path).expanduser()))
    try:
        parts = full.relative_to(Path(os.path.normpath(root))).parts
    except ValueError:
        return None
    return "/".join(parts) if parts and parts[0] in SCOPE_ROOTS else None


def written_scope_paths(command, cwd, root):
    if any(mark in command for mark in OPAQUE_TEXT):
        return text_scope_paths(command)
    try:
        tokens = shell_tokens(command)
    except ValueError:
        return text_scope_paths(command)
    found = set()
    for tokens_of_one in simple_commands(tokens):
        written = destinations(tokens_of_one)
        if written is None or any("$" in path for path in written):
            return text_scope_paths(command)
        found.update(filter(None, (scope_path(path, cwd, root) for path in written)))
    return sorted(found)


def write_problems(data, command):
    root = rules.project_dir(data)
    written = written_scope_paths(command, Path(data.get("cwd") or root), root)
    if not written:
        return []
    return citations.change_problems(data, f"This command, which writes {', '.join(written)},")


def main():
    data = rules.read_input()
    command = (data.get("tool_input") or {}).get("command") or ""
    root = rules.project_dir(data)
    problems = short_sha_problems(command)
    found, blocks, scoped = change_findings(data, command, root)
    problems += found + issue_text_problems(data, command, root) + write_problems(data, command)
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
    try:
        main()
    except Exception as error:
        rules.emit_context("PreToolUse", [f"The Bash guard hook failed ({type(error).__name__}: {error}); check .claude/hooks/guard_bash.py."])
