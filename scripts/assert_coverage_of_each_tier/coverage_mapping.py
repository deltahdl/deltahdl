import hashlib
import struct
from collections.abc import Mapping
from dataclasses import dataclass

COVFUN = b"__llvm_covfun"
ELF64_LITTLE_ENDIAN = b"\x7fELF\x02\x01"
SECTION_HEADER = struct.Struct("<IIQQQQ")
RECORD_HEADER = struct.Struct("<QIQQ")
TAG_MASK = 3
EXPANSION_BIT = 4
KIND_SHIFT = 3
FIELDS_AFTER_KIND = {0: (0, 0), 2: (0, 0), 4: (2, 0), 5: (0, 2), 6: (2, 3)}

Location = tuple[int, int]


@dataclass(frozen=True)
class MappedBranch:
    file_id: int
    start: Location
    end: Location
    true_folded: bool
    false_folded: bool


class _Reader:
    def __init__(self, data: bytes) -> None:
        self.data = data
        self.at = 0

    def number(self) -> int:
        value = shift = 0
        while True:
            byte = self.data[self.at]
            self.at += 1
            value |= (byte & 0x7F) << shift
            shift += 7
            if byte < 0x80:
                return value

    def skip(self, count: int) -> None:
        for _ in range(count):
            self.number()


def section_contents(image: bytes, name: bytes) -> bytes:
    if image[:6] != ELF64_LITTLE_ENDIAN:
        raise ValueError("the library is not a little-endian 64-bit ELF file")
    (table,) = struct.unpack_from("<Q", image, 0x28)
    entry_size, count, names = struct.unpack_from("<HHH", image, 0x3A)
    headers = [
        SECTION_HEADER.unpack_from(image, table + i * entry_size)
        for i in range(count)
    ]
    strings = headers[names][4]
    found = b""
    for name_at, _, _, _, start, size in headers:
        label_at = strings + name_at
        if image[label_at:image.index(b"\0", label_at)] == name:
            found += image[start:start + size] + bytes(-size % 8)
    if not found:
        raise LookupError(f"the library has no {name.decode()} section")
    return found


def is_dummy(function_hash: int, mapping: bytes) -> bool:
    reader = _Reader(mapping)
    if function_hash or reader.number() != 1:
        return False
    reader.skip(1)
    if reader.number():
        return False
    return reader.number() == 1 and reader.number() & TAG_MASK == 0


def records(covfun: bytes) -> dict[int, bytes]:
    kept: dict[int, tuple[int, bytes]] = {}
    at = 0
    while at < len(covfun):
        reference, size, function_hash, _ = RECORD_HEADER.unpack_from(covfun, at)
        start = at + RECORD_HEADER.size
        record = (function_hash, covfun[start:start + size])
        at = start + size + (-(start + size) % 8)
        if reference not in kept or (
            is_dummy(*kept[reference]) and not is_dummy(*record)
        ):
            kept[reference] = record
    return {reference: mapping for reference, (_, mapping) in kept.items()}


def _branch_counters(reader: _Reader, header: int) -> tuple[int, int] | None:
    if header & (TAG_MASK | EXPANSION_BIT):
        return None
    counters, others = FIELDS_AFTER_KIND[header >> KIND_SHIFT]
    read = [reader.number() for _ in range(counters)]
    reader.skip(others)
    return (read[0], read[1]) if read else None


def mapped_branches(mapping: bytes) -> tuple[MappedBranch, ...]:
    reader = _Reader(mapping)
    files = reader.number()
    reader.skip(files)
    reader.skip(2 * reader.number())
    branches = []
    for file_id in range(files):
        line = 0
        for _ in range(reader.number()):
            counters = _branch_counters(reader, reader.number())
            line += reader.number()
            start = (line, reader.number())
            end = (line + reader.number(), reader.number())
            if counters and any(c & TAG_MASK for c in counters):
                branches.append(MappedBranch(
                    file_id, start, end,
                    counters[0] & TAG_MASK == 0, counters[1] & TAG_MASK == 0,
                ))
    return tuple(branches)


def name_ref(name: str) -> int:
    digest = hashlib.md5(name.encode(), usedforsecurity=False).digest()
    return int.from_bytes(digest[:8], "little")


def mapping_of(kept: Mapping[int, bytes], name: str, first_file: str) -> bytes:
    for candidate in (name, f"{first_file}:{name}", f"{first_file};{name}"):
        if name_ref(candidate) in kept:
            return kept[name_ref(candidate)]
    raise LookupError(f"the library maps no function named {name}")
