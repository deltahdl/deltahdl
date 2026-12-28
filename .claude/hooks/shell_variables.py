import itertools
import math
import re
from collections.abc import Iterable, Iterator, Mapping, Sequence

import shell_reader
from shell_reader import Token

ASSIGNED = re.compile(r"(\w+)(\[[^\]]*\]|\+)?=(.*)", re.S)
USED = re.compile(r"\$\{(\w+)\}")
PLACE = re.compile(r"\$(?:(\d)|\{(\d+)\})")
DEFAULTED = re.compile(r"\$\{(\w+):?=")
NAME = re.compile(r"[A-Za-z_]\w*")
NOT_PLAIN = re.compile(r"[\s*?\[$]")
LISTED = re.compile(r"[\w./+:@%=,-]+")
MOST_WAYS = 1000
LOOPS = {"for", "select"}
FILLERS = {"read", "unset", "mapfile", "readarray", "getopts", "let", "wait"}
UNSEEN = {"eval", "source", "."}


def runs_unseen(words: Iterable[str]) -> bool:
    program = next(
        (
            word
            for word in words
            if word not in shell_reader.KEYWORDS and not ASSIGNED.fullmatch(word)
        ),
        "",
    )
    return program in UNSEEN


def filled_names(words: Sequence[str]) -> Iterator[str]:
    for index, word in enumerate(words):
        rest = words[index + 1:]
        if word in LOOPS:
            yield from rest[:1]
        elif word in FILLERS:
            yield from (later for later in rest if NAME.fullmatch(later))
        elif word == "printf" and rest[:1] and rest[0].startswith("-v"):
            yield from [rest[0][2:]] if len(rest[0]) > 2 else rest[1:2]
        yield from DEFAULTED.findall(word)


def loop_lists(words: Sequence[str]) -> dict[str, Sequence[str]]:
    opened = [*itertools.dropwhile(shell_reader.KEYWORDS.__contains__, words)]
    if opened[:1] == ["for"] and opened[2:3] == ["in"]:
        return {opened[1]: opened[3:]}
    return {}


def given_values(words: Sequence[str], opens_list: bool) -> Iterator[tuple[str, str | None]]:
    for index, word in enumerate(words):
        found = ASSIGNED.fullmatch(word)
        if found and found.group(3) != f"${{{found.group(1)}}}":
            name, partly, value = found.groups()
            listed = opens_list and not value and index == len(words) - 1
            yield name, None if partly or listed else value


def put_in(text: str, values: Mapping[str, str]) -> str:
    return USED.sub(lambda use: values.get(use.group(), use.group()), text)


def each_way(
    words: Sequence[Token], values: Mapping[str, Sequence[str]]
) -> Iterator[Sequence[Token]]:
    choices = {f"${{{name}}}": each for name, each in values.items() if each}
    if math.prod(map(len, choices.values())) > MOST_WAYS:
        yield words
        return
    for chosen in itertools.product(*choices.values()):
        known = dict(zip(choices, chosen, strict=True))
        yield [Token(put_in(word, known)) for word in words]


class Variables:
    def __init__(self, tokens: Iterable[Token]) -> None:
        self.given: dict[str, set[str | None]] = {}
        self.listed: dict[str, set[str | None]] = {}
        self.unseen = False
        self.handed = False
        self.args: Sequence[str] = ()
        self.collect(tokens)

    def collect(self, tokens: Iterable[Token]) -> None:
        pieces = list(shell_reader.items(tokens))
        for item, after in zip(pieces, [*pieces[1:], ""], strict=True):
            if isinstance(item, str):
                continue
            for inner in [nested for word in item for nested in word.nested]:
                self.collect(inner)
            words = shell_reader.split_redirects(item)[0]
            self.unseen = self.unseen or runs_unseen(words)
            looped = loop_lists(words)
            for name, value in [
                *given_values(words, after == "("),
                *((name, None) for name in filled_names(words)),
            ]:
                self.given.setdefault(name, set()).add(value)
                self.listed.setdefault(name, set()).update(looped.get(name, [value]))

    def own(self, text: str) -> str:
        return USED.sub(lambda use: "$" if use[1] in self.given else use[0], self.filled(text))

    def placed(self, use: re.Match[str]) -> str:
        place = int(use[1] or use[2])
        return self.args[place] if place < len(self.args) else ""

    def value(self, name: str, within: tuple[str, ...]) -> str | None:
        given = self.given.get(name, set())
        only = next(iter(given)) if len(given) == 1 else None
        if self.unseen or name in within or only is None:
            return None
        value = self.filled(only, (*within, name))
        return None if NOT_PLAIN.search(value) else value

    def filled(self, text: str, within: tuple[str, ...] = ()) -> str:
        known = {f"${{{name}}}": self.value(name, within) for name in USED.findall(text)}
        values = {use: value for use, value in known.items() if value is not None}
        text = put_in(text, values)
        return PLACE.sub(self.placed, text) if self.args else text

    def choices(self, name: str) -> list[str]:
        held = self.listed.get(name, set())
        plain = sorted(value for value in held if value and LISTED.fullmatch(value))
        unsure = self.unseen or "IFS" in self.given or len(plain) < len(held)
        return [] if unsure else plain

    def known(self, name: str) -> list[str]:
        held = {self.filled(value) for value in self.listed.get(name, set()) if value}
        return sorted(value for value in held if LISTED.fullmatch(value))

    def written_out(self, words: Sequence[Token]) -> Iterator[Sequence[Token]]:
        return each_way(words, {name: self.choices(name) for name in USED.findall(words[0])})

    def ways(self, words: Sequence[Token]) -> Iterable[Sequence[Token]]:
        names = {name for word in words for name in USED.findall(word)}
        found: dict[tuple[str, ...], Sequence[Token]] = {}
        for way in [words, *each_way(words, {name: self.known(name) for name in sorted(names)})]:
            found.setdefault(tuple(map(self.filled, way)), way)
        return found.values()

    def expanded(self, text: str) -> set[str]:
        filled = self.filled(text)
        return {filled} if "$" in filled else {filled, USED.sub("", text)}
