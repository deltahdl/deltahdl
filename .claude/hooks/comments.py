import io
import re
import tokenize
from pathlib import PurePosixPath

C_FAMILY = {".c", ".cc", ".cpp", ".cxx", ".h", ".hh", ".hpp", ".hxx", ".inc"}
SV_FAMILY = {".sv", ".svh", ".v", ".vh"}
HASH_SUFFIXES = {".yml", ".yaml", ".sh", ".cmake"}
HASH_NAMES = {"CMakeLists.txt"}
RAW_PREFIXES = {"", "u8", "u", "U", "L"}
QUOTED = re.compile(r"\"(?:\\.|[^\"\\])*\"|'[^']*'")
ALLOWED = re.compile(r"//\s*namespace\b|^\s*#!")
SCOPE = ("src/", "test/", "lib/", "scripts/", "etc/", ".github/actions/")
FILES = {"CMakeLists.txt", ".github/workflows/deltahdl.yml"}
EXEMPT = {
    "vpi_user.h",
    "sv_vpi_user.h",
    "vpi_compatibility.h",
    "svdpi.h",
    "svdpi_src.h",
    "svdpi_sv31a.h",
}
EXEMPT_PATHS = {"test/src/e2e/source_text_comments_only.sv"}


def comment_lines(path: str, text: str) -> set[int]:
    lines = text.splitlines()
    return {number for number in raw_comment_lines(path, text)
            if number > len(lines) or not ALLOWED.search(lines[number - 1])}


def raw_comment_lines(path: str, text: str) -> set[int]:
    pure = PurePosixPath(path)
    suffix = pure.suffix.lower()
    if suffix in C_FAMILY:
        return c_comment_lines(text, True)
    if suffix in SV_FAMILY:
        return c_comment_lines(text, False)
    if suffix == ".py":
        return python_comment_lines(text)
    if suffix in HASH_SUFFIXES or pure.name in HASH_NAMES:
        return hash_comment_lines(text)
    return set()


def identifier_before(text: str, index: int) -> str:
    start = index
    while start > 0 and (text[start - 1].isalnum() or text[start - 1] == "_"):
        start -= 1
    return text[start:index]


def skip_quoted(text: str, index: int, quote: str) -> int:
    position = index + 1
    while position < len(text):
        char = text[position]
        if char == "\\":
            position += 2
            continue
        if char in (quote, "\n"):
            return position + 1
        position += 1
    return position


def skip_raw(text: str, index: int) -> int:
    open_paren = text.find("(", index + 2)
    if open_paren < 0:
        return index + 2
    closing = ")" + text[index + 2:open_paren] + '"'
    end = text.find(closing, open_paren)
    return len(text) if end < 0 else end + len(closing)


def block_end(text: str, index: int) -> int:
    end = text.find("*/", index + 2)
    return len(text) if end < 0 else end + 2


def c_comment_lines(text: str, cpp: bool) -> set[int]:
    lines = set()
    index = 0
    while index < len(text):
        char = text[index]
        if text.startswith("//", index):
            lines.add(text.count("\n", 0, index) + 1)
            newline = text.find("\n", index)
            index = len(text) if newline < 0 else newline
        elif text.startswith("/*", index):
            end = block_end(text, index)
            first = text.count("\n", 0, index) + 1
            lines.update(range(first, first + text.count("\n", index, end) + 1))
            index = end
        elif (
            cpp
            and char == "R"
            and text.startswith('"', index + 1)
            and identifier_before(text, index) in RAW_PREFIXES
        ):
            index = skip_raw(text, index)
        elif char == '"':
            index = skip_quoted(text, index, '"')
        elif cpp and char == "'" and not (index > 0 and text[index - 1].isdigit()):
            index = skip_quoted(text, index, "'")
        else:
            index += 1
    return lines


class Unreadable(ValueError):
    pass


def python_comment_lines(text: str) -> set[int]:
    lines = set()
    try:
        for token in tokenize.generate_tokens(io.StringIO(text).readline):
            if token.type == tokenize.COMMENT and not (
                token.start[0] == 1 and token.string.startswith("#!")
            ):
                lines.add(token.start[0])
    except (tokenize.TokenError, SyntaxError) as error:
        raise Unreadable(f"Python's tokenize stopped: {error}") from error
    return lines


def hash_comment_lines(text: str) -> set[int]:
    lines = set()
    for number, line in enumerate(text.splitlines(), start=1):
        if number == 1 and line.startswith("#!"):
            continue
        bare = QUOTED.sub("", line)
        position = bare.find("#")
        if position == 0 or (position > 0 and bare[position - 1].isspace()):
            lines.add(number)
    return lines


def problems(path: str, content: str, added: set[int]) -> list[str]:
    in_scope = path.startswith(SCOPE) or path in FILES
    if not in_scope or PurePosixPath(path).name in EXEMPT or path in EXEMPT_PATHS:
        return []
    try:
        found = sorted(comment_lines(path, content) & added)
    except Unreadable as error:
        return [
            f"{path} cannot be read for comments ({error}); fix it so that it parses, then commit."
        ]
    if not found:
        return []
    shown = ", ".join(str(number) for number in found[:10])
    return [
        f"{path}: the change adds comments on line(s) {shown}; assert-no-comments fails on any"
        " comment."
    ]
