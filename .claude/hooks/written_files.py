import dataclasses
import os
import re
from collections.abc import Callable, Iterable, Iterator, Sequence
from pathlib import Path

import commit_files
import file_lists
import git_paths
import git_trees
import other_scripts
import program_writes
import python_values
import rules
import script_files
import script_writes
import shell_looks
import shell_reader
import shell_steps
import shell_variables
import source_reach
from program_writes import COVERED, Target
from script_files import ScriptFile
from shell_reader import Token
from shell_steps import Files, Running, Shell, Texts
from source_reach import Reach

Read = Callable[[str], list[str] | None]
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
UNREAD_PATCH = "the files of a patch the hook cannot read"
UNRESOLVED = " (from a folder the hook cannot resolve)"
UNNAMED = " (a path the hook cannot resolve)"
UNSURE = (UNRESOLVED, UNNAMED)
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
CONTAINERS = {"docker", "podman"}
SCRIPT_FLAG = re.compile(r"-[a-z]*c")
SED_IN_PLACE = re.compile(r"^-(?:i|-in-place|[a-zA-Z]*i)")
SED_SCRIPTS = {"-e", "-f", "--expression", "--file"}
GIT_PATHSPECS = {"checkout", "restore", "rm"}
GIT_WHOLE_PATH = {"mv", "rm", "checkout", "restore", "update-index"}


def text_scope_paths(command: str) -> list[str]:
    text = shell_looks.beside_looks(command)
    hinted = WRITE_HINT.search(text) or DELETE_HINT.search(text)
    paths = set(SCOPED.findall(text)) if hinted else set()
    for target in REDIRECT.findall(text):
        paths.update(SCOPED.findall(" " + target))
    return sorted(paths)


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


def git_destinations(rest: Sequence[Token], shell: Shell) -> list[Target]:
    given, rest = git_paths.parts(rest)
    if not rest or shell_looks.git_leaves_files(rest[0], rest[1:], shell.variables.filled):
        return []
    if rest[0] not in GIT_WHOLE_PATH | GIT_PATCHES:
        return git_trees.changed(shell, given, rest)
    if rest[0] in GIT_PATHSPECS:
        found = git_trees.changed(shell, given, rest)
        return found + git_paths.covered(shell, given, rest)
    return [
        dataclasses.replace(target, path=path)
        for folder in git_paths.bases(shell, given)[0]
        for target in git_named(rest, folder, shell)
        for path in under(folder, [target.path])
    ]


def git_named(rest: Sequence[Token], folder: str, shell: Shell) -> list[Target]:
    if rest[0] == "mv":
        return program_writes.moved(*commit_files.options(rest[1:], program_writes.PLAIN))
    if rest[0] in GIT_WHOLE_PATH:
        return [Target(word) for word in rest[1:] if not word.startswith("-")]

    def read(name: str) -> list[str] | None:
        return shell.read(os.path.join(folder, name))

    patched = git_patch_destinations(rest[0], rest[1:], read, shell.stdin_texts)
    return list(map(Target, patched))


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


def formatted(rest: Sequence[str]) -> list[str]:
    return [word for word in rest if not word.startswith("-")] if "-i" in rest else []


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


FINDERS: dict[str, Callable[[Sequence[Token], Shell], Iterable[Target]]] = {
    "clang-format": lambda rest, _: map(Target, formatted(rest)),
    "find": lambda rest, shell: file_lists.acted_on(rest, shell, every),
    "git": git_destinations,
    "patch": lambda rest, shell: map(Target, patch_destinations(rest, shell)),
    "sed": lambda rest, _: map(Target, sed_destinations(rest)),
    "xargs": lambda rest, shell: file_lists.handed(rest, shell, every),
}
WRITERS = program_writes.PROGRAMS.keys() | FINDERS.keys() | OPAQUE


def destinations(words: Sequence[Token], shell: Shell) -> list[Target]:
    if not words:
        return []
    name, rest = os.path.basename(words[0]), words[1:]
    inside = {os.path.basename(word) for word in rest} if name in CONTAINERS else set()
    if "$" in words[0] or inside & WRITERS:
        return [Target(shell_steps.UNKNOWN)]
    opaque = name in OPAQUE | script_files.SHELLS or script_writes.PYTHON.fullmatch(name)
    found = [Target(shell_steps.UNKNOWN)] if opaque else []
    if name in program_writes.PROGRAMS:
        found += program_writes.targets(name, rest)
    if name in FINDERS:
        found += FINDERS[name](rest, shell)
    script = script_writes.given(words, shell)
    return [*found, *(script.targets if script else other_scripts.given(words, shell))]


def scoped(shell: Shell, written: Iterable[Target]) -> set[str]:
    found: set[str] = set()
    for target in written:
        if target.path == UNREAD_PATCH:
            found.add(target.path)
            continue
        given = shell.variables.filled(target.path)
        for text, cwd in shell.meant(target.path):
            asked = target if text == given else Target(target.path)
            found |= placed(shell, asked, text, cwd)
    return found


def filled(shell: Shell, text: str) -> list[str]:
    return [each for each in sorted(shell.variables.expanded(text)) if each]


def placed(shell: Shell, target: Target, text: str, cwd: Path | None) -> set[str]:
    if cwd is None and not rules.from_home(text).is_absolute():
        return {target.path + (UNNAMED if "$" in text else UNRESOLVED)}
    where, root = cwd or shell.root, shell.root
    how = Reach(target.whole(text), target.folds)
    names = source_reach.reached(text, where, root, how)
    if target.only:
        names = {name for name in names if source_reach.holds(root / name, target.only)}
    if names:
        return {target.path + UNNAMED} if "$" in text else names
    for inner in program_writes.landed(text, map(shell.variables.filled, target.sources)):
        inside = source_reach.reached(inner, where, root, Reach(whole=True))
        names |= {inner + UNNAMED} if inside and "$" in inner else inside
    return names


def handed_on(words: Sequence[Token], shell: Shell) -> list[str]:
    name, *rest = [shell.variables.filled(word) for word in words] or [""]
    name = os.path.basename(name)
    if name == "eval":
        return [" ".join(rest)]
    if name == "git":
        return git_trees.runs(words[1:])
    if name in script_files.SHELLS:
        flags = [place for place, word in enumerate(rest) if SCRIPT_FLAG.fullmatch(word)]
        fed = [text for given in shell.stdin_texts() for text in given or ()]
        return rest[flags[0] + 1:][:1] if flags else fed
    script = script_writes.given(words, shell)
    return [*script.commands] if script else []


def every(words: Sequence[Token], shell: Shell) -> Iterator[Target]:
    yield from destinations(words, shell)
    for text in handed_on(words, shell):
        yield from ran(text, shell)
    for script in script_files.given(words, shell):
        yield from from_file(script, shell)


def ran(text: str, shell: Shell, script: ScriptFile | None = None) -> Iterator[Target]:
    tokens, _ = shell_reader.attempt(text)
    known, files = shell_variables.Variables(tokens), shell.command.files
    if script:
        known.args = [str(script.path), *script.args]
        files = Files(files.texts, files.opened | {script.path})
    inner = type(shell)(shell.command.cwds, shell.command.cwds, shell.root, known)
    inner.command = Running(set(), files=files)
    for at, found in writes(inner, tokens):
        moved = at.command.cwds != shell.command.cwds
        for target in found:
            yield from settled(at, target, moved)


def settled(shell: Shell, target: Target, moved: bool) -> Iterator[Target]:
    own = shell.variables.own
    if target.path in (UNREAD_PATCH, shell_steps.UNKNOWN) or not moved:
        yield dataclasses.replace(
            target, path=own(target.path), sources=[own(each) for each in target.sources]
        )
        return
    for text, cwd in shell.meant(target.path):
        text, sources = own(text), [placed_in(cwd, own(each)) for each in target.sources]
        yield dataclasses.replace(target, path=placed_in(cwd, text), sources=sources)


def placed_in(cwd: Path | None, text: str) -> str:
    if text.startswith("$") or rules.from_home(text).is_absolute():
        return text
    return os.path.join(shell_steps.UNKNOWN if cwd is None else cwd, text)


def named_in(script: ScriptFile, target: Target) -> Target:
    if target.path != python_values.UNKNOWN:
        return target
    return dataclasses.replace(target, path=f"{target.path} in {script.path.name}")


def from_file(script: ScriptFile, shell: Shell) -> Iterator[Target]:
    if script.program in script_files.SHELLS | script_files.INSIDE:
        found = [*ran(script.text, shell, script)]
    elif script.program in script_files.OTHERS:
        found = [Target(path, COVERED) for path in other_scripts.written(script.text) if path]
    else:
        argv = [str(script.path), *script.args]
        read = script_writes.read(script.text, argv, lambda _: python_values.UNKNOWN)
        commands = read.commands if read else ()
        found = [named_in(script, target) for target in (read.targets if read else ())]
        found += [each for text in commands for each in ran(text, shell, script)]
    names_sources = SCOPED.search(script.text)
    for target in found:
        if names_sources or source_reach.known_start(target.path) is not None:
            yield target


def writes(shell: Shell, tokens: Iterable[Token]) -> Iterator[tuple[Shell, list[Target]]]:
    for at, targets, readings in shell_steps.steps(shell, tokens):
        script_files.keep(targets, readings, at)
        found = [target for words in readings for target in every(words, at)]
        yield at, [*map(Target, targets), *found]


def written_scope_paths(command: str, cwd: Path, root: Path) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    guessed = bool(broken)
    found: set[str] = set()
    for shell, written in writes(Shell.first(tokens, cwd, root), tokens):
        guessed = guessed or any("$" in text for to in written for text in filled(shell, to.path))
        found |= scoped(shell, [to for to in written if to.path != shell_steps.UNKNOWN])
    return sorted(
        found | set(text_scope_paths(command)) if guessed else found,
        key=lambda path: (len(path), path),
    )
