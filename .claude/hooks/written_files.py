import itertools
import os
import re
from collections.abc import Callable, Iterable, Iterator, Sequence
from pathlib import Path

import citations
import commit_files
import rules
import shell_looks
import shell_reader
import shell_steps
from shell_reader import Token
from shell_steps import Shell, Texts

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
SED_IN_PLACE = re.compile(r"^-(?:i|-in-place|[a-zA-Z]*i)")
SED_SCRIPTS = {"-e", "-f", "--expression", "--file"}
WHOLE_PATH = {"mv", "tee", "rm", "unlink"}
GIT_WHOLE_PATH = {"mv", "rm", "checkout", "restore", "update-index"}
WRITERS = WHOLE_PATH | OPAQUE | {"git", "patch", "cp", "sed", "clang-format"}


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
        return [shell_steps.UNKNOWN]
    if name in CONTAINERS:
        return [shell_steps.UNKNOWN for word in rest if os.path.basename(word) in WRITERS]
    if name in WHOLE_PATH or name == "clang-format" and "-i" in rest:
        return [word for word in rest if not word.startswith("-")]
    if name in ("git", "patch"):
        return git_destinations(rest, shell) if name == "git" else patch_destinations(rest, shell)
    finders = {"cp": cp_destinations, "sed": sed_destinations}
    return finders[name](rest) if name in finders else []


def scope_path(path: str, cwd: Path, root: Path) -> str | None:
    if not path:
        return None
    full = Path(os.path.normpath(cwd / rules.from_home(path)))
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
    parent = rules.from_home(folder + slash)
    if not known or ".." in rest.split("/") or cwd is None and not parent.is_absolute():
        return True
    reached = os.path.join(os.path.normpath((cwd or root) / parent), start)
    scopes = [f"{root}/{scope}" for scope in citations.CHANGE_SCOPE]
    return any(scope.startswith(reached) or reached.startswith(scope) for scope in scopes)


def scoped(shell: Shell, written: Iterable[str]) -> set[str]:
    found: set[str] = set()
    for path in filter(None, written):
        if path == UNREAD_PATCH:
            found.add(path)
            continue
        for text, cwd in itertools.product(shell.variables.expanded(path), shell.command.cwds):
            place = scoped_text(shell, path, text, cwd)
            if place is not None:
                found.add(place)
    return found


def scoped_text(shell: Shell, path: str, text: str, cwd: Path | None) -> str | None:
    if "$" in text:
        return path + UNNAMED if may_reach_scope(text, cwd, shell.root) else None
    if cwd is None and not rules.from_home(text).is_absolute():
        return path + UNRESOLVED
    return scope_path(text, cwd or shell.root, shell.root)


def writes(shell: Shell, tokens: Iterable[Token]) -> Iterator[tuple[Shell, Sequence[str]]]:
    for at, targets, readings in shell_steps.steps(shell, tokens):
        yield at, [*targets, *(path for words in readings for path in destinations(words, at))]


def written_scope_paths(command: str, cwd: Path, root: Path) -> list[str]:
    tokens, broken = shell_reader.attempt(command)
    guessed = bool(broken)
    found: set[str] = set()
    for shell, written in writes(Shell.first(tokens, cwd, root), tokens):
        guessed = guessed or any(
            "$" in text for path in written for text in shell.variables.expanded(path)
        )
        found |= scoped(shell, [path for path in written if path != shell_steps.UNKNOWN])
    return sorted(
        found | set(text_scope_paths(command)) if guessed else found,
        key=lambda path: (len(path), path),
    )
