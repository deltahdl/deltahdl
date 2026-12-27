import os
import re
from collections.abc import Iterator, Sequence

from program_writes import COVERED, Target
from shell_reader import Token
from shell_steps import Shell

LITERAL = r"(?:'([^'\n]*)'|\"([^\"\n]*)\"|`([^`\n]*)`|q[qw]?[({]([^)}\n]*)[)}])"
LITERALS = re.compile(LITERAL)
MODULES = r"(?:\b(?:fs|fsp|promises|Dir|File|FileUtils|IO|Pathname)\.|require\([^)]*\)\.)"
ON_ONE = re.compile(
    rf"(?:{MODULES}(?:append|binwrite|createWriteStream|delete|remove|rm|touch|truncate|unlink"
    r"|write)\w*|\b(?:truncate|unlink)\b)\s*\(?\s*"
)
ON_TWO = re.compile(
    rf"(?:{MODULES}(?:copy|cp|link|ln|move|mv|rename|symlink)\w*"
    r"|\b(?:copy|move|rename)\b(?=\s*[('\"$]))\s*\(?\s*"
)
OPENED = re.compile(r"\b(?:open|openSync|sysopen)\b\s*\(?([^;\n]*)")
MODE = re.compile(r"['\"](?:[wax][bt]?\+?[bt]?|r[bt]?\+[bt]?)(?::[^'\"]*)?['\"]|O_(?:WRONLY|RDWR)")
ONTO = re.compile(r"['\"]\s*\+?[<>]*>(?::[\w()-]+)*\s*([^'\"]*)['\"]|['\"]\+<['\"]")
READS = {"awk", "gawk", "node", "perl", "ruby"}


def literals(text: str) -> list[str]:
    return ["".join(found) for found in LITERALS.findall(text)]


def leading(text: str, count: int) -> list[str] | None:
    found = re.match(r"\s*,\s*".join([LITERAL] * count), text)
    return literals(found[0]) if found else None


def opened(text: str) -> Iterator[list[str] | None]:
    for call in OPENED.findall(text):
        onto = ONTO.search(call)
        if onto:
            yield [onto[1]] if onto[1] else literals(call[onto.end():]) or None
        elif MODE.search(call):
            yield leading(call, 1)


def written(text: str) -> list[str]:
    calls = [leading(text[call.end():], 1) for call in ON_ONE.finditer(text)]
    calls += [leading(text[call.end():], 2) for call in ON_TWO.finditer(text)]
    calls += opened(text)
    known = [path for paths in calls for path in paths or ()]
    return literals(text) if None in calls else known


def given(words: Sequence[Token], shell: Shell) -> list[Target]:
    if not words or os.path.basename(words[0]) not in READS:
        return []
    texts = [shell.variables.filled(word) for word in words[1:]]
    texts += [text for each in shell.stdin_texts() for text in each or ()]
    return [Target(path, COVERED) for text in texts for path in written(text) if path]
