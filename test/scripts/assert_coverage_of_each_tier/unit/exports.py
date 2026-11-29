import struct
from collections.abc import Sequence
from typing import Any

from assert_coverage_of_each_tier.coverage_mapping import (
    COVFUN,
    name_ref,
    records,
)

ROOT = "/w/deltahdl"
CODE = 0
EXPANSION = 1
BRANCH_KIND = 4


def region(
    span: tuple[int, int, int, int], count: int, file_id: int = 0,
    kind: int = CODE, expanded: int = 0,
) -> list[int]:
    return [*span, count, file_id, expanded, kind]


def branch(
    line: int, column: int, true_count: int, false_count: int,
    file_id: int = 0,
) -> list[int]:
    return [line, column, line, column + 1, true_count, false_count, file_id,
            0, 4]


def function(
    name: str, paths: list[str], regions: list[list[int]],
    branches: list[list[int]] | None = None,
) -> dict[str, Any]:
    return {
        "name": name,
        "count": 1,
        "regions": regions,
        "branches": branches or [],
        "filenames": [f"{ROOT}/{p}" for p in paths],
    }


def file_entry(
    path: str, lines: tuple[int, int], branches: tuple[int, int],
) -> dict[str, Any]:
    return {
        "filename": f"{ROOT}/{path}",
        "summary": {
            "lines": {"count": lines[0], "covered": lines[1]},
            "branches": {"count": branches[0], "covered": branches[1]},
        },
    }


def export(
    files: list[dict[str, Any]], functions: list[dict[str, Any]],
) -> dict[str, Any]:
    return {"data": [{"files": files, "functions": functions}]}


LOAD = function("_ZN5delta4LoadEv", ["src/a.cpp"], [region((10, 20, 12, 2), 0)])
PURE = function(
    "src/a.cpp;_ZN12_GLOBAL__N_14PureEv", ["src/a.cpp"],
    [region((1, 10, 3, 2), 1)], [branch(2, 7, 1, 0)],
)
LOAD_BODY = ("src/a.cpp", 10, 20)
A_CPP = file_entry("src/a.cpp", (6, 3), (2, 1))


def uleb(*values: int) -> bytes:
    encoded = bytearray()
    for value in values:
        while value >= 0x80:
            encoded.append(value & 0x7F | 0x80)
            value >>= 7
        encoded.append(value)
    return bytes(encoded)


def mapping(
    raw: dict[str, Any], folds: Sequence[tuple[bool, bool]] = (),
) -> bytes:
    files = len(raw["filenames"])
    sides = list(folds) or [(False, False)] * len(raw["branches"])
    encoded = uleb(files, *range(files), 0)
    for file_id in range(files):
        own = [(b, f) for b, f in zip(raw["branches"], sides) if b[6] == file_id]
        encoded += uleb(len(own))
        line = 0
        for b, (true_folded, false_folded) in own:
            encoded += uleb(BRANCH_KIND << 3, int(not true_folded),
                            int(not false_folded), b[0] - line, b[1],
                            b[2] - b[0], b[3])
            line = b[0]
    return encoded


def record(name: str, encoded: bytes, function_hash: int = 1) -> bytes:
    data = struct.pack("<QIQQ", name_ref(name), len(encoded), function_hash, 0)
    return data + encoded + bytes(-len(encoded + data) % 8)


def covfun(*functions: dict[str, Any]) -> bytes:
    return b"".join(record(f["name"], mapping(f)) for f in functions)


def library(*functions: dict[str, Any]) -> dict[int, bytes]:
    return records(covfun(*functions))


def elf(sections: dict[bytes, bytes]) -> bytes:
    named = {**sections, b".shstrtab": b"\0" + b"".join(
        n + b"\0" for n in [*sections, b".shstrtab"]
    )}
    image = bytearray(b"\x7fELF\x02\x01" + bytes(58))
    headers = [bytes(64)]
    name_at = 1
    for name, content in named.items():
        headers.append(struct.pack("<IIQQQQ", name_at, 1, 0, 0, len(image),
                                   len(content)) + bytes(24))
        image += content
        name_at += len(name) + 1
    struct.pack_into("<Q", image, 0x28, len(image))
    struct.pack_into("<HHH", image, 0x3A, 64, len(headers), len(headers) - 1)
    return bytes(image) + b"".join(headers)


def elf_mapping(*functions: dict[str, Any]) -> bytes:
    return elf({COVFUN: covfun(*functions)})
