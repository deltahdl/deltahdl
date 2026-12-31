import itertools
import os
import re
from collections.abc import Sequence
from pathlib import Path

import git_paths
import design_readings
import guard_bash
import local_builds
import program_writes
import rules
import run_texts
import script_files
import shell_reader
import shell_steps
import source_reach
import written_files
from program_writes import Target
from source_reach import Reach

GIT = ".git"
EDITS = {"Edit", "NotebookEdit", "Write"}
AGENT_TOOLS = {
    "Bash",
    "Glob",
    "Grep",
    "Read",
    "StructuredOutput",
    "ToolSearch",
    "WebFetch",
    "WebSearch",
}
CHECKERS = {"mypy", "py.test", "pylint", "pytest"}
SESSION_SCRIPTS = {"autopilot.py", "local_build.py"}
GIT_CHANGES = {
    "add",
    "am",
    "apply",
    "bisect",
    "branch",
    "checkout",
    "checkout-index",
    "cherry-pick",
    "clean",
    "commit",
    "config",
    "filter-branch",
    "gc",
    "merge",
    "mv",
    "notes",
    "prune",
    "pull",
    "push",
    "read-tree",
    "rebase",
    "reflog",
    "remote",
    "repack",
    "replace",
    "reset",
    "restore",
    "revert",
    "rm",
    "sparse-checkout",
    "stash",
    "submodule",
    "switch",
    "tag",
    "update-index",
    "update-ref",
    "worktree",
}
GIT_LOOKS = re.compile(
    r"apply .*--(?:check|numstat|stat|summary)\b"
    r"|bisect (?:log|view)\b"
    r"|branch -a"
    r"|(?:branch|tag)(?:$| -[lnrv]| --(?:all|column|contains|format|list|merged|no-contains"
    r"|no-merged|points-at|remotes|show-current|sort|verbose)\b)"
    r"|config (?:[^-\s]\S*$|.*--(?:get|list)|(?:-\S+ )*(?:-l|get|list)\b)"
    r"|(?:notes|remote|submodule)(?:$| (?:-v|--verbose|get-url|list|show|status|summary)\b)"
    r"|reflog(?! (?:delete|drop|expire)\b)"
    r"|(?:sparse-checkout|stash|worktree) (?:list|show)\b"
)
GH_REPOSITORY = {"-R", "--repo"}
GH_LOOKS = re.compile(
    r"[\w-]*|(?:completion|help|search|status|version) .*|(?:gist|repo) clone"
    r"|[\w-]+ (?:checks?|diff|download|get|(?:\w+-)?list|status|token|verify|view|watch)"
)
GH_API_SENDS = {"-f", "-F", "--field", "--raw-field", "--input"}
GH_API_VALUED = "FHfqXpt"
NO_TOOL = (
    "An agent of this type may use {tools}, and {tool} is none of them: what it does stays with the"
    " session that started the agent."
)
INSTEAD = (
    " This {call} has {found}. Look another way, work on a git clone in a folder outside the"
    " repository, or report what has to be done."
)
CHANGES_NOTHING = (
    "An agent of this type may run any program and keep files of its own outside the repository,"
    " but it changes nothing in the repository or on GitHub, and it builds and tests nothing."
    + INSTEAD
)
CHANGES_FILES = (
    "An agent may run any program and change files of the repository, those of deltahdl once it has"
    " shown and declared the clauses itself. What git holds, what stands on GitHub, and every build"
    " and test run stay with the session that started it." + INSTEAD
)
UNREAD = "quoting that the hook cannot read, which a script file of its own would settle"
READER_ASKS = {(".claude/scripts/lrm.py", asked) for asked in ("related", "search", "show")} | {
    (".claude/hooks/design_readings.py", "read")
}
READER_SEES = (
    "You read a design against IEEE 1800-2023 alone: open the files you were given, and run"
    " python3 .claude/scripts/lrm.py show, search or related, or python3"
    " .claude/hooks/design_readings.py read, one plain command to a call. Nothing else is open to"
    " you, so that your reading owes nothing to deltahdl or to the session."
)
READER_IS_TOLD = (
    "An lrm-reader reads a design without knowing what anyone expects of it. Its prompt is the"
    " paths that python3 .claude/hooks/design_readings.py hand prints and nothing else, and no"
    " message follows it: start a new one instead."
)


class SureShell(shell_steps.Shell):

    def after_move(
        self, words: Sequence[shell_reader.Token], cwds: set[Path | None]
    ) -> set[shell_steps.State]:
        return {state for state in super().after_move(words, cwds) if state[1] == "ok"}

    def meant(self, text: str) -> list[tuple[str, Path | None]]:
        cwds = self.command.cwds
        sure = cwds if len(cwds) == 1 or all(map(self.holds, cwds)) else {None}
        return [(self.variables.filled(text), cwd) for cwd in sure]


def in_repository(shell: shell_steps.Shell, text: str, kept: str = "") -> bool:
    named = shell.variables.filled(text)
    if not named or "$" in named:
        return False
    places = [shell_steps.moved(cwd, rules.from_home(named)) for cwd in shell.command.cwds]
    return bool(places) and all(
        place is not None and rules.place_in(shell.root / kept, place) is not None
        for place in places
    )


def changes(shell: shell_steps.Shell, target: Target, kept: str) -> bool:
    if in_repository(shell, target.path, kept):
        return True
    text = shell.variables.filled(target.path)
    inner = program_writes.landed(text, map(shell.variables.filled, target.sources))
    asked = [(text, target.whole(text)), *((each, True) for each in inner)]
    known = [(each, whole) for each, whole in asked if each and "$" not in each]
    return bool(shell.command.cwds) and all(
        cwd is not None and any(
            source_reach.reached(each, cwd, shell.root, Reach(whole, sources=[Path(kept).parts]))
            for each, whole in known
        )
        for cwd in shell.command.cwds
    )


def git_problem(words: Sequence[shell_reader.Token], shell: shell_steps.Shell) -> str | None:
    given, rest = git_paths.parts(words)
    if not rest or rest[0] not in GIT_CHANGES or GIT_LOOKS.match(" ".join(rest)):
        return None
    inside = [
        any(map(shell.holds, place.folders())) for place in git_paths.places(shell, given)
    ]
    return f"git {rest[0]}" if rest[0] == "push" or inside and all(inside) else None


def letters(word: str, valued: str) -> str:
    if not word.startswith("-") or word.startswith("--"):
        return ""
    end = next((at for at, letter in enumerate(word) if letter in valued), len(word))
    return word[1:end + 1]


def gh_api_method(words: Sequence[str]) -> str:
    method, sent = "", "GET"
    for word, after in itertools.zip_longest(words, words[1:], fillvalue=""):
        name, equals, value = word.partition("=")
        read = letters(word, GH_API_VALUED)
        if {name, f"-{read[-1:]}"} & GH_API_SENDS:
            sent = "POST"
        elif read[-1:] == "X":
            method = word[len(read) + 1:].removeprefix("=") or after
        elif name == "--method":
            method = value if equals else after
    return (method or sent).upper()


def gh_problem(words: Sequence[str]) -> str | None:
    if words and words[0] == "api":
        asks = "graphql" in words and not any("mutation" in word for word in words)
        method = gh_api_method(words[1:])
        return None if asks or method in ("GET", "HEAD") else f"gh api with {method}"
    named, stream = [], iter(words)
    for word in stream:
        if word in GH_REPOSITORY:
            next(stream, None)
        elif not word.startswith("-"):
            named.append(word)
    asked = " ".join(named[:2])
    return None if GH_LOOKS.fullmatch(asked) else f"gh {asked}"


def reserved(name: str, words: Sequence[str]) -> list[str]:
    if local_builds.INTERPRETER.fullmatch(name):
        given = [word for word in words[1:] if not word.startswith("-")]
        name = os.path.basename(given[0]) if given else ""
    modules = {module for flag, module in itertools.pairwise(words) if flag == "-m"}
    return sorted({name} & (CHECKERS | SESSION_SCRIPTS) | modules & CHECKERS)


def program_problems(
    words: Sequence[shell_reader.Token], shell: shell_steps.Shell
) -> list[str]:
    name = os.path.basename(words[0]) if words else ""
    if name in ("git", "gh"):
        problem = git_problem(words[1:], shell) if name == "git" else gh_problem(words[1:])
        return [problem] if problem else []
    return [f"a run of {run}" for run in reserved(name, words)]


def bash_problems(command: str, cwd: Path, root: Path, kept: str = "") -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    if broken:
        return [UNREAD]
    found = []
    if guard_bash.build_problems(command) or guard_bash.local_check_problems(command):
        found.append("a build, a test run or a check left to CI")
    first = SureShell.first(tokens, cwd, root)
    for shell, targets, readings in shell_steps.steps(first, tokens):
        script_files.keep(targets, readings, shell)
        found += [f"a change to {path}" for path in targets if in_repository(shell, path, kept)]
        for words in readings:
            found += program_problems(words, shell)
            for at, inner in run_texts.inner_runs(words, shell):
                found += program_problems(inner, at)
            written = written_files.every(words, shell) if words[:1] != ["git"] else ()
            found += [f"a change to {each.path}" for each in written if changes(shell, each, kept)]
    return list(dict.fromkeys(found))


def was_handed(scratch: Path | None, name: str) -> bool:
    place = Path(name)
    return (
        scratch is not None and place.is_file()
        and place.resolve().parent == design_readings.folder(scratch).resolve()
    )


def reader_may(data: rules.Event) -> bool:
    given = data.get("tool_input") or {}
    if data.get("tool_name") == "Read":
        return was_handed(rules.scratch_dir(data), given.get("file_path") or "")
    tokens, broken = shell_reader.attempt(given.get("command") or "")
    is_plain = not broken and all(
        isinstance(token, shell_reader.Word) and not token.nested for token in tokens
    )
    return is_plain and tokens[:1] == ["python3"] and tuple(tokens[1:3]) in READER_ASKS


def agent_problems(data: rules.Event) -> list[str]:
    if data.get("agent_type") == rules.READER:
        return [] if reader_may(data) else [READER_SEES]
    tool, given = data.get("tool_name") or "", data.get("tool_input") or {}
    looks_only = data.get("agent_type") in rules.LOOKERS
    tools = AGENT_TOOLS if looks_only else AGENT_TOOLS | EDITS
    if tool not in tools:
        return [NO_TOOL.format(tools=", ".join(sorted(tools)), tool=tool)]
    root = rules.project_dir(data)
    if tool in EDITS:
        path = given.get("file_path") or given.get("notebook_path") or ""
        in_git = rules.place_in(root / GIT, Path(path).resolve()) is not None
        found, call = [f"a change to {path}"] if in_git else [], "edit"
    else:
        cwd, kept = Path(data.get("cwd") or root), "" if looks_only else GIT
        found, call = bash_problems(given.get("command") or "", cwd, root, kept), "command"
    told = CHANGES_NOTHING if looks_only else CHANGES_FILES
    return [told.format(call=call, found="; ".join(found))] if found else []


def start_problems(data: rules.Event) -> list[str]:
    given, scratch = data.get("tool_input") or {}, rules.scratch_dir(data)
    if given.get("isolation"):
        return ["An agent runs here, without isolation, so that these hooks see what it does."]
    told = (given.get("prompt") or "").split()
    is_reader = given.get("subagent_type") == rules.READER
    if is_reader and not (told and all(was_handed(scratch, name) for name in told)):
        return [READER_IS_TOLD]
    return []


def message_problems(data: rules.Event) -> list[str]:
    scratch, to = rules.scratch_dir(data), (data.get("tool_input") or {}).get("to")
    is_reader = scratch and to and (design_readings.folder(scratch) / str(to)).is_dir()
    return [READER_IS_TOLD] if is_reader else []


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        problems = agent_problems(data)
    elif data.get("tool_name") == "Agent":
        problems = start_problems(data)
    elif data.get("tool_name") == "SendMessage":
        problems = message_problems(data)
    else:
        problems = []
    if problems:
        rules.deny(problems, [])


if __name__ == "__main__":
    main()
