import dataclasses
import os
import re
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence

import commit_files
import source_reach
from commit_files import Syntax
from shell_reader import Token

WRITTEN = "written"
REMOVED = "removed"
COVERED = "covered"
BETWEEN_NAMES = re.compile(r"/(?![^{}]*\})")
HERE = ("", ".", "..")
ELSEWHERE = re.compile(r"[^/$]*:")
Given = Mapping[str, Sequence[Token]]


@dataclasses.dataclass(frozen=True)
class Target:
    path: str
    kind: str = WRITTEN
    sources: Sequence[str] = ()
    folds: bool = False
    only: Sequence[str] = ()

    def whole(self, text: str) -> bool:
        itself = os.path.basename(text.rstrip("/")) in (".", "..")
        return self.kind == COVERED or self.kind == REMOVED and not itself


def landed(folder: str, sources: Iterable[str]) -> list[str]:
    names = [
        BETWEEN_NAMES.split(each)[-1]
        for source in sources
        if source
        for each in source_reach.alternatives(source)
    ]
    return [os.path.join(folder, source_reach.ANY if name in HERE else name) for name in names]


def each(_: Given, names: Iterable[Token]) -> list[Target]:
    return [Target(name) for name in names]


def removed(_: Given, names: Iterable[Token]) -> list[Target]:
    return [Target(name, REMOVED) for name in names]


def copied(given: Given, names: Sequence[Token]) -> list[Target]:
    folders = given.get("target-directory", ())
    if folders:
        return [Target(folders[-1], sources=names)]
    return [Target(names[-1], sources=names[:-1])] if len(names) > 1 else []


def moved(given: Given, names: Sequence[Token]) -> list[Target]:
    gone = names if "target-directory" in given else names[:-1]
    return removed(given, gone) + [
        dataclasses.replace(to, sources=[source.rstrip("/") for source in to.sources])
        for to in copied(given, names)
    ]


def linked(given: Given, names: Sequence[Token]) -> list[Target]:
    return copied(given, names) or [Target(".", sources=names)]


def installed(given: Given, names: Sequence[Token]) -> list[Target]:
    return [] if given.keys() & {"d", "directory"} else copied(given, names)


def contents(names: Iterable[str]) -> list[str]:
    return [f"{name}/" for name in names]


def merged(given: Given, names: Sequence[Token]) -> list[Target]:
    sources = () if "c" in given else contents(names[:-1])
    return [Target(name, sources=sources) for name in names[1:][-1:]]


def synced(given: Given, names: Sequence[Token]) -> list[Target]:
    if len(names) < 2 or given.keys() & {"n", "dry-run", "list-only"}:
        return []
    *sources, to = names
    gone = [Target(name, COVERED) for name in sources if "remove-source-files" in given]
    if ELSEWHERE.match(to):
        return gone
    kind = COVERED if any(name.startswith("del") for name in given) else WRITTEN
    apart = given.keys() & {"R", "relative", "files-from"}
    return [*gone, Target(to, kind, contents(sources) if apart else sources)]


def dumped(_: Given, names: Iterable[Token]) -> list[Target]:
    return [Target(name.removeprefix("of=")) for name in names if name.startswith("of=")]


def put_out(given: Given, _: Iterable[Token]) -> list[Target]:
    return [Target(name) for name in given.get("output", ())]


def cut_up(_: Given, names: Sequence[Token]) -> list[Target]:
    prefix = names[1] if len(names) > 1 else "x"
    return [Target(f"{prefix}aa")]


def fetched(given: Given, names: Iterable[Token]) -> list[Target]:
    folder = os.path.join("", *given.get("output-dir", ()))
    own = given.keys() & {"O", "remote-name", "remote-name-all"}
    addresses = [os.path.basename(name.partition("?")[0]) for name in names if own]
    files = [*given.get("output", ()), *filter(None, addresses)]
    return [Target(os.path.join(folder, name)) for name in files]


def unpacked(folder: str, members: Iterable[Token]) -> list[Target]:
    return [Target(os.path.join(folder, name), COVERED) for name in members] or [
        Target(folder or ".", sources=[source_reach.ANY])
    ]


def tarred(given: Given, names: Sequence[Token]) -> list[Target]:
    if given.keys() & {"c", "r", "u", "create", "append", "update"}:
        gone = names if "remove-files" in given else ()
        return [Target(name) for name in given.get("file", ())] + [
            Target(name, COVERED) for name in gone
        ]
    if not given.keys() & {"x", "extract", "get"} or given.keys() & {"O", "to-stdout"}:
        return []
    renamed = given.keys() & {"strip-components", "s", "transform", "xform"}
    return unpacked(os.path.join("", *given.get("directory", ())), () if renamed else names)


def unzipped(given: Given, names: Sequence[Token]) -> list[Target]:
    if not names or given.keys() & set("cZlptvz"):
        return []
    members = () if given.keys() & {"j", "x"} else names[1:]
    return unpacked(os.path.join("", *given.get("d", ())), members)


def squeezed(given: Given, names: Iterable[Token]) -> list[Target]:
    looks = {"c", "l", "t", "stdout", "to-stdout", "list", "test"}
    return [] if given.keys() & looks else each(given, names)


def edited(_: Given, names: Iterable[Token]) -> list[Target]:
    return [Target(name) for name in names if not name.startswith("+")]


def in_place(given: Given, names: Sequence[Token]) -> list[Target]:
    if "in-place" not in given:
        return []
    return each(given, names if given.keys() & {"e", "E"} else names[1:])


def included(given: Given, names: Sequence[Token]) -> list[Target]:
    if "inplace" not in {*given.get("include", ())}:
        return []
    return each(given, names if given.keys() & {"file", "source"} else names[1:])


def takes(letters: str, *names: str, **meant: str) -> Syntax:
    return Syntax(meant, (), (*letters, *names))


def dashed(words: Sequence[Token]) -> Iterator[Token]:
    if not words or words[0].startswith("-"):
        yield from words
        return
    after = iter(words[1:])
    for letter in words[0]:
        yield Token(f"-{letter}")
        if TAR.letters.get(letter, letter) in TAR.valued:
            yield next(after, Token())
    yield from after


PLAIN = takes("")
COPY = takes("", "suffix", "target-directory", S="suffix", t="target-directory")
INSTALL = takes(
    "Bfgmo", "group", "mode", "owner", "suffix", "target-directory", t="target-directory"
)
SYNC = Syntax(
    {},
    ("delete", "dry-run", "list-only", "relative", "remove-source-files"),
    (
        *"@BMTef",
        *("address", "backup-dir", "block-size", "bwlimit", "checksum-choice", "checksum-seed"),
        *("chmod", "chown", "compare-dest", "compress-choice", "compress-level", "contimeout"),
        *("copy-dest", "debug", "exclude", "exclude-from", "files-from", "filter", "groupmap"),
        *("iconv", "include", "include-from", "info", "link-dest", "log-file", "log-file-format"),
        *("max-delete", "max-size", "min-size", "modify-window", "out-format", "partial-dir"),
        *("password-file", "port", "protocol", "remote-option", "rsh", "rsync-path"),
        *("skip-compress", "sockopts", "suffix", "temp-dir", "timeout", "usermap"),
    ),
)
SORT = takes(
    "STkt",
    *("batch-size", "buffer-size", "compress-program", "field-separator", "files0-from", "key"),
    *("output", "parallel", "random-source", "sort", "temporary-directory"),
    o="output",
)
SPLIT = takes(
    "Cablnpt",
    *("additional-suffix", "bytes", "filter", "line-bytes", "lines", "number", "separator"),
    "suffix-length",
)
FETCH = takes("ACDEFHKPQTUXYbcdehmrtuwxyz", "output", "output-dir", o="output")
TAR = takes(
    "FIKLNTVXbgs",
    *("after-date", "directory", "exclude", "exclude-from", "file", "files-from", "format"),
    *("group", "include", "mode", "newer", "options", "owner", "strip-components", "to-command"),
    *("transform", "use-compress-program", "xform"),
    C="directory",
    f="file",
)
EDITOR = takes("STUWcituw")
ONE_LINERS = takes("EIe", i="in-place", M="module", m="module")
AWK = takes("Fv", "file", "include", "source", e="source", f="file", i="include")
PROGRAMS: dict[str, tuple[Syntax, Callable[[Given, Sequence[Token]], list[Target]]]] = {
    "awk": (AWK, included),
    "bsdtar": (TAR, tarred),
    "cp": (COPY, copied),
    "curl": (FETCH, fetched),
    "dd": (PLAIN, dumped),
    "ditto": (takes("", "arch", "bom", "lang", "zlibCompressionLevel"), merged),
    "ed": (takes("p"), edited),
    "ex": (EDITOR, edited),
    "gawk": (AWK, included),
    "gtar": (TAR, tarred),
    "gunzip": (takes("S", "suffix"), squeezed),
    "gzip": (takes("S", "suffix"), squeezed),
    "install": (INSTALL, installed),
    "ln": (COPY, linked),
    "mv": (COPY, moved),
    "nvim": (EDITOR, edited),
    "perl": (ONE_LINERS, in_place),
    "rm": (PLAIN, removed),
    "rsync": (SYNC, synced),
    "ruby": (ONE_LINERS, in_place),
    "sort": (SORT, put_out),
    "split": (SPLIT, cut_up),
    "tar": (TAR, tarred),
    "tee": (PLAIN, each),
    "touch": (takes("Adrt", "date", "reference", "time"), each),
    "truncate": (takes("rs", "reference", "size"), each),
    "unlink": (PLAIN, each),
    "unzip": (takes("Pd"), unzipped),
    "vi": (EDITOR, edited),
    "vim": (EDITOR, edited),
}


def targets(name: str, words: Sequence[Token]) -> list[Target]:
    syntax, find = PROGRAMS[name]
    asked = dashed(words) if syntax is TAR else words
    return find(*commit_files.options(asked, syntax))
