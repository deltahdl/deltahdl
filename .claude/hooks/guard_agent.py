import os
import re
from collections.abc import Iterable, Sequence
from pathlib import Path

import guard_bash
import rules
import shell_looks
import shell_reader

AGENT_TOOLS = {"Read", "Grep", "Glob", "Bash", "WebFetch"}
READ_COMMANDS = {
    "[",
    "basename",
    "cat",
    "cd",
    "cmp",
    "column",
    "comm",
    "cut",
    "diff",
    "dirname",
    "done",
    "du",
    "echo",
    "egrep",
    "esac",
    "false",
    "fgrep",
    "fi",
    "find",
    "for",
    "grep",
    "head",
    "jq",
    "ls",
    "nl",
    "popd",
    "printf",
    "pushd",
    "pwd",
    "read",
    "readlink",
    "realpath",
    "rg",
    "sed",
    "sort",
    "stat",
    "tail",
    "test",
    "tr",
    "true",
    "type",
    "uniq",
    "wc",
    "which",
}
FIND_WRITES = {
    "-exec",
    "-execdir",
    "-ok",
    "-okdir",
    "-delete",
    "-fprint",
    "-fprint0",
    "-fprintf",
    "-fls",
}
GIT_GLOBALS = {"--no-pager", "-P", "--no-optional-locks", "--literal-pathspecs"}
GIT_READS = {
    "blame",
    "cat-file",
    "describe",
    "diff",
    "for-each-ref",
    "grep",
    "log",
    "ls-files",
    "ls-tree",
    "merge-base",
    "name-rev",
    "rev-list",
    "rev-parse",
    "shortlog",
    "show",
    "status",
}
GIT_WRITES = ("--output", "-O", "--open-files-in-pager")
GIT_GREP_VALUED = "ABCefm"
GH_READS = {
    "issue": {"view", "list", "status"},
    "pr": {"view", "list", "diff", "checks", "status"},
    "run": {"view", "list"},
    "repo": {"view"},
    "release": {"view", "list"},
    "label": {"list"},
}
GH_VALUED = "qtRLslaASBHjeubm"
GH_API_WRITES = {"f", "F", "--field", "--raw-field", "--input"}
GH_API_VALUED = "FHfqXpt"
SORT_WRITES = ("--output", "--compress-program")
RG_RUNS = ("--pre", "--hostname-bin")
LRM_READS = {"show", "search"}
QUIET = "/dev/null"
WRAPPERS = {"env", "sudo", "command", "time", "nohup", "nice", "exec", "builtin"}
HEREDOC_BODY = re.compile(r"<<-?\s*(['\"]?)(\w+)\1[^\n]*\n(.*?)\n\2[ \t]*(?:\n|$)", re.S)
OPAQUE_TEXT = ("$(", "`", ">(", "<(")


def shortened(word: str, options: Iterable[str]) -> bool:
    name = word.partition("=")[0]
    return len(name) > 2 and any(
        option.startswith(name) for option in options if option.startswith("--")
    )


def letters(word: str, valued: str) -> str:
    if not word.startswith("-") or word.startswith("--"):
        return ""
    end = next((at for at, letter in enumerate(word) if letter in valued), len(word))
    return word[1:end + 1]


def option_problem(name: str, words: Sequence[str]) -> str | None:
    if name == "find" and FIND_WRITES & set(words):
        return "find with an action that runs or writes"
    if name == "sed" and not shell_looks.prints_lines(words):
        return "sed that does more than print lines by number"
    if name == "sort" and any(
        word.startswith(SORT_WRITES) or shortened(word, SORT_WRITES) or "o" in letters(word, "")
        for word in words
    ):
        return "sort with an output file"
    if name == "rg" and any(word.startswith(RG_RUNS) for word in words):
        return "rg with a preprocessor command"
    if name == "uniq" and len([word for word in words if not word.startswith("-")]) > 1:
        return "uniq with an output file"
    return None


def git_problem(words: Sequence[str]) -> str | None:
    rest = list(words)
    while rest and rest[0].startswith("-"):
        option = rest.pop(0)
        if option == "-C" and rest:
            rest.pop(0)
        elif option not in GIT_GLOBALS:
            return f"git {option}"
    if not rest or rest[0] not in GIT_READS:
        return "git " + (rest[0] if rest else "with no subcommand")
    writing = [
        word
        for word in rest[1:]
        if word.startswith(GIT_WRITES)
        or shortened(word, GIT_WRITES)
        or rest[0] == "grep"
        and "O" in letters(word, GIT_GREP_VALUED)
    ]
    return f"git {rest[0]} {writing[0]}" if writing else None


def gh_problem(words: Sequence[str]) -> str | None:
    if words and words[0] == "api":
        return gh_api_problem(words[1:])
    if any(word.partition("=")[0] == "--web" or "w" in letters(word, GH_VALUED) for word in words):
        return "gh with --web"
    if words and words[0] == "search":
        return None
    if len(words) < 2 or words[1] not in GH_READS.get(words[0], set()):
        return "gh " + " ".join(words[:2])
    return None


def gh_api_problem(words: Sequence[str]) -> str | None:
    for index, word in enumerate(words):
        name, equals, value = word.partition("=")
        read = letters(word, GH_API_VALUED)
        if {name, read[-1:]} & GH_API_WRITES:
            return f"gh api {word}"
        if read[-1:] == "X":
            equals = value = word[len(read) + 1:].removeprefix("=")
        elif name != "--method":
            continue
        method = value if equals else "".join(words[index + 1:index + 2])
        if method.upper() != "GET":
            return f"gh api {word} {method}".rstrip()
    return None


def python_problem(words: Sequence[str]) -> str | None:
    if not words or Path(words[0]).name != "lrm.py":
        return "python3 with anything but .claude/scripts/lrm.py"
    rest = list(words[1:])
    while rest and rest[0].startswith("-"):
        option = rest.pop(0)
        if option == "--doc" and rest:
            rest.pop(0)
    if not rest or rest[0] not in LRM_READS:
        return "lrm.py " + (rest[0] if rest else "with no subcommand")
    return None


def word_problem(words: Sequence[str]) -> str | None:
    if not words:
        return None
    if "$" in words[0]:
        return f"a command named by a variable ({words[0]})"
    name, rest = os.path.basename(words[0]), words[1:]
    if name in ("python", "python3") or name.startswith("python3."):
        return python_problem(rest)
    if name in ("git", "gh"):
        return git_problem(rest) if name == "git" else gh_problem(rest)
    return option_problem(name, rest) if name in READ_COMMANDS else name


def plain_option(word: str, valued: str) -> bool:
    return word == "--" or not word.startswith("--") and not set(word) & set(valued + "S")


def command_words(args: Sequence[str]) -> tuple[Sequence[str], list[str]]:
    refused: list[str] = []
    while args and (args[0] in shell_reader.KEYWORDS or guard_bash.ASSIGNMENT.match(args[0])):
        args = args[1:]
    while args and os.path.basename(args[0]) in WRAPPERS:
        name, valued = os.path.basename(args[0]), guard_bash.RUNNERS[os.path.basename(args[0])][0]
        start = 1 + guard_bash.program_starts(args[1:], valued)[-1]
        refused += [
            f"{name} {word}"
            for word in args[1:start]
            if word.startswith("-") and not plain_option(word, valued)
        ]
        args = args[start:]
    return args, refused


def unexpanded(match: re.Match[str]) -> str:
    return match.group(0).split("\n", 1)[0] + "\n" if match.group(1) else match.group(0)


def bash_problems(command: str) -> list[str]:
    if any(mark in HEREDOC_BODY.sub(unexpanded, command) for mark in OPAQUE_TEXT):
        return [
            "a command substitution or process substitution, whose command the hook cannot check: "
            "run the inner command on its own first"
        ]
    try:
        tokens = shell_reader.read(command)
    except ValueError:
        return ["a command the hook cannot parse"]
    problems = []
    for item in shell_reader.items(tokens):
        if isinstance(item, str) or not item:
            continue
        args, targets, _ = shell_reader.split_redirects(item)
        problems += [f"output written to {target}" for target in targets if target != QUIET]
        words, refused = command_words(args)
        problems += refused + [
            f"the environment setting {arg}"
            for arg in args[: len(args) - len(words)]
            if guard_bash.ASSIGNMENT.match(arg)
        ]
        problem = word_problem(words)
        if problem:
            problems.append(problem)
    return list(dict.fromkeys(problems))


def agent_call_problems(tool_input: rules.Event) -> list[str]:
    if tool_input.get("isolation"):
        return ["An agent runs here, without isolation, so that these hooks hold it to reading."]
    return []


def agent_tool_problems(data: rules.Event) -> list[str]:
    tool = data.get("tool_name") or ""
    if tool not in AGENT_TOOLS:
        return [
            f"An agent may only read: {tool} is not one of {', '.join(sorted(AGENT_TOOLS))}; every"
            " edit, commit, push and gh write stays in the main session."
        ]
    if tool != "Bash":
        return []
    found = bash_problems((data.get("tool_input") or {}).get("command") or "")
    if not found:
        return []
    return [f"An agent runs only read-only commands, and this one has: {'; '.join(found)}. Find a "
            "read-only way, or report what could not be checked."]


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        problems = agent_tool_problems(data)
    elif data.get("tool_name") == "Agent":
        problems = agent_call_problems(data.get("tool_input") or {})
    else:
        problems = []
    if problems:
        rules.deny(problems, [])


if __name__ == "__main__":
    main()
