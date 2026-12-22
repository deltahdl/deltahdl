import functools
import re

from workflow_triggers import indent

HEADER = re.compile(
    r"^\s*(?!(?:return|else|case|throw|delete|new|goto|co_return)\b)"
    r"[\w:<>*&,\s]*?[\w>*&]\s+[*&]?([~\w:]+)\s*\("
)
NOT_FUNCTIONS = {
    "if",
    "for",
    "while",
    "switch",
    "catch",
    "sizeof",
    "alignof",
    "decltype",
    "static_assert",
}
TYPE_BODY = re.compile(r"^\s*(?:template\s*<.*>\s*)?(?:class|struct|union|enum)\b[^;(]*$")
NOT_CODE = re.compile(
    r"\"(?:\\.|[^\"\\\n])*\"|'(?:\\.|[^'\\\n])*'|//[^\n]*|/\*.*?\*/|^[ \t]*#[^\n]*",
    re.DOTALL | re.MULTILINE,
)
STATEMENT = re.compile(r"\s*(?:else\s+)?(?:if|for|while|switch|catch)\b")


def header_name(line: str) -> str | None:
    found = HEADER.match(line)
    if not found or line.rstrip().endswith(";"):
        return None
    name = found.group(1).split("::")[-1]
    return None if name in NOT_FUNCTIONS else name


def enclosing_function(source: str, number: int) -> str | None:
    lines = source.splitlines()
    target = min(number, len(lines)) - 1
    while target >= 0 and not lines[target].strip():
        target -= 1
    if target < 0:
        return None
    own = header_name(lines[target])
    if own:
        return own
    depth = indent(lines[target])
    if lines[target].strip().startswith("}"):
        depth += 1
    for line in reversed(lines[:target]):
        stripped = line.strip()
        if not stripped or stripped.startswith(("//", "#", "}")):
            continue
        if indent(line) >= depth:
            continue
        depth = indent(line)
        if TYPE_BODY.match(line):
            return ""
        name = header_name(line)
        if name:
            return name
        if depth == 0:
            return None
    return None


@functools.cache
def open_bodies(source: str) -> list[list[str]]:
    code = NOT_CODE.sub(lambda found: re.sub(r"[^\n]", " ", found.group()), source)
    bodies: list[list[str]] = []
    opened: list[str] = []
    header = ""
    for line in code.splitlines(keepends=True):
        bodies.append(list(opened))
        for letter in line:
            if letter == "{":
                opened.append(header)
                bodies[-1].append(header)
            elif letter == "}" and opened:
                opened.pop()
            header = "" if letter in "{};" else header + letter
    return bodies


def encloses(source: str, number: int, pattern: re.Pattern[str]) -> bool:
    return any(
        pattern.search(header) and not STATEMENT.match(header)
        for header in open_bodies(source)[number - 1]
    )
