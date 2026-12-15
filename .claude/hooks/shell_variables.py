import re

import shell_reader

ASSIGNED = re.compile(r"(\w+)(\[[^\]]*\]|\+)?=(.*)", re.S)
USED = re.compile(r"\$\{(\w+)\}")
DEFAULTED = re.compile(r"\$\{(\w+):?=")
NAME = re.compile(r"[A-Za-z_]\w*")
NOT_PLAIN = re.compile(r"[\s*?\[$]")
LOOPS = {"for", "select"}
FILLERS = {"read", "unset", "mapfile", "readarray", "getopts", "let", "wait"}
UNSEEN = {"eval", "source", "."}


def runs_unseen(words):
    program = next((word for word in words if word not in shell_reader.KEYWORDS and not ASSIGNED.fullmatch(word)), "")
    return program in UNSEEN


def filled_names(words):
    for index, word in enumerate(words):
        rest = words[index + 1:]
        if word in LOOPS:
            yield from rest[:1]
        elif word in FILLERS:
            yield from (later for later in rest if NAME.fullmatch(later))
        elif word == "printf" and rest[:1] and rest[0].startswith("-v"):
            yield from [rest[0][2:]] if len(rest[0]) > 2 else rest[1:2]
        yield from DEFAULTED.findall(word)


def given_values(words, opens_list):
    for index, word in enumerate(words):
        found = ASSIGNED.fullmatch(word)
        if found and found.group(3) != f"${{{found.group(1)}}}":
            name, partly, value = found.groups()
            listed = opens_list and not value and index == len(words) - 1
            yield name, None if partly or listed else value


class Variables:
    def __init__(self, tokens):
        self.given = {}
        self.unseen = False
        self.collect(tokens)

    def collect(self, tokens):
        pieces = list(shell_reader.items(tokens))
        for item, after in zip(pieces, pieces[1:] + [""]):
            if isinstance(item, str):
                continue
            for inner in [nested for word in item for nested in word.nested]:
                self.collect(inner)
            words = shell_reader.split_redirects(item)[0]
            self.unseen = self.unseen or runs_unseen(words)
            for name, value in [*given_values(words, after == "("), *((name, None) for name in filled_names(words))]:
                self.given.setdefault(name, set()).add(value)

    def value(self, name, within):
        given = self.given.get(name, set())
        if self.unseen or name in within or len(given) != 1 or None in given:
            return None
        value = self.filled(next(iter(given)), (*within, name))
        return None if NOT_PLAIN.search(value) else value

    def filled(self, text, within=()):
        values = {name: self.value(name, within) for name in USED.findall(text)}
        return USED.sub(lambda use: use.group() if values[use.group(1)] is None else values[use.group(1)], text)

    def expanded(self, text):
        filled = self.filled(text)
        return {filled} if "$" in filled else {filled, USED.sub("", text)}
