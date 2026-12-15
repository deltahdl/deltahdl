import argparse
import json
import re
import subprocess
import sys
from collections.abc import Iterable, Mapping
from pathlib import Path
from typing import Any

USAGE = """Print a clause of an IEEE standard from its PDF, so a claim about it rests on its text.

python3 .claude/scripts/lrm.py show 10.9 7.9.11      the clauses' own text, in parts
python3 .claude/scripts/lrm.py show 10.9.1 --part 2  a later part of a long clause
python3 .claude/scripts/lrm.py search 'default correspondence'
python3 .claude/scripts/lrm.py --doc 1800.2-2020 show 5.3
python3 .claude/scripts/lrm.py work 6.18 26.3        the clauses the next change is held against
python3 .claude/scripts/lrm.py work --none "<reason>"  the next change rests on no clause (#5531)

A clause's own text runs from its heading to the next heading of any level.
Each part printed ends with a marker line that the hooks record as read.
work prints a marker line that the hooks record as the clauses declared for
the next change to src/, test/src/ or lib/cpp/, once each has been shown whole.
work --none declares instead that the next change rests on no clause: its commit
carries the line "No clause: <reason>", and the hooks refuse that commit unless
every difference in it is mechanical (.claude/hooks/mechanical.py lists the kinds).
"""

DOCS = {
    "1800-2023": Path.home() / "IEEE 1800-2023.pdf",
    "1800.2-2020": Path.home() / "IEEE 1800.2-2020.pdf",
}
CACHE = Path.home() / ".cache" / "deltahdl-lrm"
PART_LINES = 180
HEADING = re.compile(
    r"^ {4}(?:(\d+)\. (\S.*)|(\d+(?:\.\d+)+) (\S.*)|Annex ([A-Z])\s*$|([A-Z](?:\.\d+)+) (\S.*))$"
)
NOISE = re.compile(
    r"Copyright ©|Authorized licensed use|Downloaded IEEE|December +reserved|Restrictions apply"
    r"|^\s*IEEE Std 1800|^\s*IEEE Standard for|^\s*\d{1,4}\s*$"
)
MARKER = "[lrm-read {doc} {clause} part {part}/{parts} lines {lines}]"
WORK_MARKER = "[lrm-work {doc} {clauses}]"
NONE_MARKER = "[lrm-work-none] {reason}"
Entry = dict[str, Any]


def text_path(doc: str) -> Path:
    return CACHE / f"{doc}.txt"


def index_path(doc: str) -> Path:
    return CACHE / f"{doc}.index.json"


def ensure_text(doc: str) -> Path:
    path = text_path(doc)
    if path.is_file():
        return path
    CACHE.mkdir(parents=True, exist_ok=True)
    partial = path.with_name(path.name + ".partial")
    subprocess.run(["pdftotext", "-layout", str(DOCS[doc]), str(partial)], check=True)
    partial.replace(path)
    return path


def heading_of(line: str) -> tuple[str, str] | None:
    found = HEADING.match(line)
    if not found:
        return None
    if found.group(1):
        return found.group(1), found.group(2).strip()
    if found.group(3):
        return found.group(3), found.group(4).strip()
    if found.group(5):
        return found.group(5), "Annex " + found.group(5)
    return found.group(6), found.group(7).strip()


def key_of(clause: str) -> list[str]:
    return clause.split(".")


def bumped(part: str) -> str:
    return str(int(part) + 1) if part.isdigit() else chr(ord(part) + 1)


def follows(previous: str | None, clause: str) -> bool:
    if previous is None:
        return clause == "1"
    old, new = key_of(previous), key_of(clause)
    if new == old + ["1"]:
        return True
    if any(new == old[:depth] + [bumped(old[depth])] for depth in range(len(old))):
        return True
    return new == ["A"] and old[0].isdigit()


def build_index(doc: str) -> dict[str, Entry]:
    lines = ensure_text(doc).read_text(errors="replace").splitlines()
    headings, previous = [], None
    for number, line in enumerate(lines):
        found = heading_of(line)
        if found is None or "....." in line:
            continue
        clause, title = found
        if follows(previous, clause):
            headings.append((clause, title, number))
            previous = clause
    clauses = {}
    for position, (clause, title, start) in enumerate(headings):
        end = headings[position + 1][2] if position + 1 < len(headings) else len(lines)
        children = [h[0] for h in headings[position + 1:] if h[0].startswith(clause + ".")]
        clauses[clause] = {"title": title, "start": start, "end": end, "children": children}
    index_path(doc).write_text(json.dumps(clauses))
    return clauses


def load_index(doc: str) -> dict[str, Entry]:
    path = index_path(doc)
    if path.is_file():
        clauses: dict[str, Entry] = json.loads(path.read_text())
        return clauses
    return build_index(doc)


def normalize(clause: str) -> str:
    clause = clause.strip().lstrip("§").rstrip(".")
    found = re.fullmatch(r"Annex\s+([A-Z])", clause)
    return found.group(1) if found else clause


def own_lines(doc: str, entry: Entry) -> list[str]:
    lines = text_path(doc).read_text(errors="replace").splitlines()[entry["start"]:entry["end"]]
    kept = [
        line.rstrip()[4:] if line.startswith("    ") else line.rstrip()
        for line in lines
        if not NOISE.search(line)
    ]
    while kept and not kept[-1].strip():
        kept.pop()
    squeezed: list[str] = []
    blank = False
    for line in kept:
        if not line.strip():
            if not blank:
                squeezed.append("")
            blank = True
            continue
        squeezed.append(line)
        blank = False
    return squeezed


def parts_of(lines: list[str]) -> list[list[str]]:
    return [
        lines[start : start + PART_LINES] for start in range(0, max(len(lines), 1), PART_LINES)
    ] or [[]]


def show(doc: str, clauses: Iterable[str], part: int) -> int:
    index = load_index(doc)
    status = 0
    for raw in clauses:
        clause = normalize(raw)
        entry = index.get(clause)
        if entry is None:
            print(f"§{clause}: no such clause in IEEE {doc}.", file=sys.stderr)
            status = 1
            continue
        chunks = parts_of(own_lines(doc, entry))
        if not 1 <= part <= len(chunks):
            print(f"§{clause} has {len(chunks)} part(s).", file=sys.stderr)
            status = 1
            continue
        print(f"=== IEEE {doc} §{clause} {entry['title']} (part {part} of {len(chunks)})")
        print("\n".join(chunks[part - 1]))
        shown = len(chunks[part - 1])
        if entry["children"]:
            direct = [c for c in entry["children"] if c.count(".") == clause.count(".") + 1]
            print(f"--- subclauses: {', '.join(direct)}")
        if part < len(chunks):
            print(
                f"--- continue with: python3 .claude/scripts/lrm.py --doc {doc} show {clause}"
                f" --part {part + 1}"
            )
        print(MARKER.format(doc=doc, clause=clause, part=part, parts=len(chunks), lines=shown))
    return status


def clause_at(index: Mapping[str, Entry], number: int) -> str | None:
    best = None
    for clause, entry in index.items():
        if entry["start"] <= number < entry["end"]:
            best = clause
    return best


def search(doc: str, pattern: str) -> int:
    index = load_index(doc)
    regex = re.compile(pattern, re.I)
    for number, line in enumerate(text_path(doc).read_text(errors="replace").splitlines()):
        if regex.search(line) and not NOISE.search(line):
            clause = clause_at(index, number)
            if clause is not None:
                print(f"§{clause}: {line.strip()}")
    return 0


def work(doc: str, clauses: Iterable[str]) -> int:
    index = load_index(doc)
    chosen: list[str] = []
    for raw in clauses:
        clause = normalize(raw)
        if clause not in index:
            print(f"§{clause}: no such clause in IEEE {doc}; nothing is declared.", file=sys.stderr)
            return 1
        if clause not in chosen:
            chosen.append(clause)
    print(
        f"Declaring from IEEE {doc} for the next change to src/, test/src/ or lib/cpp/:"
        f" {', '.join('§' + c for c in chosen)}."
    )
    print(WORK_MARKER.format(doc=doc, clauses=",".join(chosen)))
    return 0


def work_none(reason: str) -> int:
    reason = " ".join(reason.split())
    if not reason:
        print(
            "work --none needs a reason, which the commit repeats; nothing is declared.",
            file=sys.stderr,
        )
        return 1
    print(
        "Declaring that the next change to src/, test/src/ or lib/cpp/ rests on no clause. Its"
        f" commit carries the line 'No clause: {reason}', and is refused unless every difference in"
        " it is mechanical."
    )
    print(NONE_MARKER.format(reason=reason))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description=USAGE, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--doc", default="1800-2023", choices=sorted(DOCS))
    sub = parser.add_subparsers(dest="command", required=True)
    shown = sub.add_parser("show")
    shown.add_argument("clauses", nargs="+")
    shown.add_argument("--part", type=int, default=1)
    found = sub.add_parser("search")
    found.add_argument("pattern")
    declared = sub.add_parser("work")
    declared.add_argument("clauses", nargs="*")
    declared.add_argument("--none", metavar="REASON")
    sub.add_parser("index")
    args = parser.parse_args()
    if args.command == "show":
        return show(args.doc, args.clauses, args.part)
    if args.command == "search":
        return search(args.doc, args.pattern)
    if args.command == "work":
        if args.none is not None:
            if args.clauses:
                parser.error("work takes clauses or --none, not both")
            return work_none(args.none)
        if not args.clauses:
            parser.error("work needs clauses, or --none with a reason")
        return work(args.doc, args.clauses)
    build_index(args.doc)
    return 0


if __name__ == "__main__":
    sys.exit(main())
