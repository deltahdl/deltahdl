import argparse
import html
import json
import math
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterable, Mapping
from pathlib import Path
from typing import Any, NamedTuple

USAGE = """Print a clause of an IEEE standard from its PDF, so a claim about it rests on its text.

python3 .claude/scripts/lrm.py show 10.9 7.9.11      the clauses' own text, in parts
python3 .claude/scripts/lrm.py show 10.9.1 --part 2  a later part of a long clause
python3 .claude/scripts/lrm.py search 'default correspondence'
python3 .claude/scripts/lrm.py related 11.4.14.3 7.8 --term associative --term stream
                                                     the clauses a question is researched in
python3 .claude/scripts/lrm.py --doc 1800.2-2020 show 5.3
python3 .claude/scripts/lrm.py work 6.18 26.3        the clauses the next change is held against
python3 .claude/scripts/lrm.py work --none "<reason>"  the next change rests on no clause (#5531)
python3 .claude/scripts/lrm.py work --for 13977 6.18  what the next change is for

A clause's own text runs from its heading to the next heading of any level.
The text is laid out from the PDF's runs of type, keeping what the type says:
`x` is set in boldface red there, a literal token of a syntax rule (§1.6), or in
constant-width type inside a line of prose; ^x is raised, as a footnote mark or an
exponent, and _x lowered, as a subscript. Each part names the PDF pages it comes
from: a figure, a table's ruling or a symbol drawn as a picture is only there, so
read those pages with the Read tool.
Each part printed ends with a marker line that the hooks record as read.
related takes the clause of every construct a question touches and a term (a regular
expression) for each of the two or more things whose meeting it asks about. It lists
the clauses above and below each clause, those it names, those that name it, its
sisters and cousins that hold a term, and every other clause that holds all the terms.
The hooks refuse the label 'needs decision' until each has been shown whole and is
answered for in the issue (.claude/hooks/decisions.py).
work prints a marker line that the hooks record as the clauses declared for
the next change to src/, test/src/ or lib/cpp/, once each has been shown whole.
work --none declares instead that the next change rests on no clause: its commit
carries the line "No clause: <reason>", and the hooks refuse that commit unless
every difference in it is mechanical (.claude/hooks/mechanical.py lists the kinds).
work --for names what the next change is for: a job that failed in CI by its name,
or an issue or a task of the task list. While work of a higher priority is open, the
hooks refuse a declaration that names none of it (.claude/hooks/priorities.py).
"""

DOCS = {
    "1800-2023": Path.home() / "IEEE 1800-2023.pdf",
    "1800.2-2020": Path.home() / "IEEE 1800.2-2020.pdf",
}
CACHE = Path.home() / ".cache" / "deltahdl-lrm"
LAYOUT = 2
PART_LINES = 180
PAGE_BREAK = "\f"
HEADING = re.compile(
    r"^ {4}(?:(\d+)\. +(\S.*)|(\d+(?:\.\d+)+) +(\S.*)|Annex ([A-Z])\s*$|([A-Z](?:\.\d+)+) +(\S.*))$"
)
TEXT_RUN = re.compile(
    r'<text top="(-?\d+)" left="(-?\d+)" width="(-?\d+)" height="(-?\d+)" font="(\d+)">(.*)</text>$'
)
PAGE_TAG = re.compile(r'<page [^>]*height="(\d+)"')
DIGITS = re.compile(r"\d+")
FONT_SPEC = re.compile(r'<fontspec id="(\d+)" [^>]*family="([^"]*)" color="#([0-9a-fA-F]{6})"')
TAG = re.compile(r"<[^>]*>")
SCRIPTS = {"raised": "^", "lowered": "_"}
EDGE = 0.15
SYMBOLS = str.maketrans({
    "\uf0e1": "\u27e8",
    "\uf0f1": "\u27e9",
    "\uf0e5": "\u2211",
    "\uf0e6": "\u239b",
    "\uf0f6": "\u239e",
    "\uf0e8": "\u239d",
    "\uf0f8": "\u23a0",
    "\uf8e7": "\u2014",
    "\uf6da": "\u00ae",
})
MARKER = "[lrm-read {doc} {clause} part {part}/{parts} lines {lines}]"
WORK_MARKER = "[lrm-work {doc} {clauses}]"
NONE_MARKER = "[lrm-work-none] {reason}"
RELATED_MARKER = "[lrm-related {doc} from {asked} need {need}]"
CODE_SPAN = re.compile(r"`[^`]*`")
REFERENCE = re.compile(
    r"(?<!excerpt from )\b(?:Clause|Annex) (\d+|[A-Z])\b(?!\.\d)"
    r"|(?:\b(?:[Ss]ee|[Ii]n|[Aa]s|at|of|and|or|by|to|through|from|with|per|under|also|than"
    r"|[Ss]ubclauses?|Clause|Annex)\s|[(\[,;\u2014]\s?|\.\s)"
    r"((?:\d+|[A-Z])(?:\.\d+)+)(?![\d.]*\d)"
)
Entry = dict[str, Any]


class Run(NamedTuple):
    top: int
    left: int
    width: int
    height: int
    text: str
    kind: str

    @property
    def bottom(self) -> int:
        return self.top + self.height


def text_path(doc: str) -> Path:
    return CACHE / f"{doc}.layout{LAYOUT}.txt"


def index_path(doc: str) -> Path:
    return CACHE / f"{doc}.layout{LAYOUT}.index.json"


def font_kind(family: str, color: str) -> str:
    red, green, blue = (int(color[at : at + 2], 16) for at in (0, 2, 4))
    if red >= 0xC0 and max(green, blue) <= 0x40:
        return "literal"
    if any(word in family.lower() for word in ("courier", "mono")):
        return "code"
    return "plain"


class Page(NamedTuple):
    height: int
    runs: list[Run]


def read_runs(xml: str) -> list[Page]:
    fonts: dict[str, str] = {}
    pages: list[Page] = []
    for line in xml.split("\n"):
        if line.startswith("<page "):
            tag = PAGE_TAG.match(line)
            if tag is None:
                raise ValueError(f"pdftohtml gave a page lrm.py cannot read: {line}")
            pages.append(Page(int(tag.group(1)), []))
        elif spec := FONT_SPEC.search(line):
            fonts[spec.group(1)] = font_kind(spec.group(2), spec.group(3))
        elif line.startswith("<text"):
            found = TEXT_RUN.match(line)
            if found is None or not pages:
                raise ValueError(f"pdftohtml gave a line lrm.py cannot read: {line}")
            top, left, width, height = (int(found.group(number)) for number in range(1, 5))
            text = html.unescape(TAG.sub("", found.group(6))).translate(SYMBOLS)
            pages[-1].runs.append(Run(top, left, width, height, text, fonts[found.group(5)]))
    return pages


def lines_of(runs: list[Run]) -> list[list[Run]]:
    lines: list[list[Run]] = []
    for run in sorted(runs, key=lambda run: (run.bottom, run.left)):
        if lines:
            tallest = max(lines[-1], key=lambda other: other.height)
            shared = min(tallest.bottom, run.bottom) - max(tallest.top, run.top)
            if 2 * shared >= min(run.height, tallest.height):
                lines[-1].append(run)
                continue
        lines.append([run])
    return [sorted(line, key=lambda run: run.left) for line in lines]


def mark_of(run: Run, tallest: Run, prose: bool) -> str:
    if not run.text.strip():
        return ""
    if run.height < tallest.height and run.bottom <= tallest.bottom - 3:
        return "raised"
    lower = run.top >= tallest.top + 3 and run.bottom >= tallest.bottom + 2
    if run.height < tallest.height and lower:
        return "lowered"
    if run.kind == "literal" or (run.kind == "code" and prose):
        return "literal"
    return ""


def rendered(mark: str, text: str) -> str:
    core = text.strip()
    if not mark or not core:
        return text
    lead, trail = text[: len(text) - len(text.lstrip())], text[len(text.rstrip()) :]
    if mark in SCRIPTS:
        bare = core.isalnum() or len(core) == 1
        return lead + SCRIPTS[mark] + (core if bare else f"({core})") + trail
    fence = "``" if "`" in core else "`"
    pad = " " if "`" in core else ""
    return f"{lead}{fence}{pad}{core}{pad}{fence}{trail}"


def line_text(line: list[Run], margin: int, width: float) -> str:
    tallest = max(line, key=lambda run: run.height)
    prose = any(run.kind == "plain" and run.text.strip() for run in line)
    pieces: list[list[str]] = []
    end = line[0].left
    for run in line:
        gap = run.left - end
        spaces = 0 if -width < gap < 0.3 * width else max(1, round(gap / width))
        mark = mark_of(run, tallest, prose)
        if pieces and pieces[-1][0] in SCRIPTS and run.text[:1].isalnum():
            spaces = max(1, spaces)
        if pieces and (pieces[-1][1].endswith(" ") or run.text.startswith(" ")):
            spaces = max(0, spaces - 1)
        if pieces and mark and pieces[-1][0] == mark:
            pieces[-1][1] += " " * spaces + run.text
        else:
            pieces += [["", " " * spaces], [mark, run.text]]
        end = max(end, run.left + run.width)
    indent = " " * max(0, 4 + round((line[0].left - margin) / width))
    return (indent + "".join(rendered(mark, text) for mark, text in pieces)).rstrip()


def words_of(line: list[Run]) -> str:
    return "".join(run.text for run in line).strip()


def furniture_edges(pages: list[tuple[int, list[list[Run]]]]) -> tuple[float, float]:
    seen: Counter[tuple[bool, int, int, str]] = Counter()
    for height, lines in pages:
        seen.update({
            (
                min(run.top for run in line) < height / 2,
                min(run.top for run in line),
                max(run.bottom for run in line),
                DIGITS.sub("#", words_of(line)),
            )
            for line in lines
            if words_of(line)
            and not EDGE * height <= min(run.top for run in line) <= (1 - EDGE) * height
        })
    least = max(2, len(pages) // 4)
    recurring = [key for key, count in seen.items() if count >= least]
    header = max((bottom for upper, _, bottom, _ in recurring if upper), default=-math.inf)
    footer = min((top for upper, top, _, _ in recurring if not upper), default=math.inf)
    return header, footer


def body_of(pages: list[Page]) -> list[list[list[Run]]]:
    laid = [(page.height, lines_of(page.runs)) for page in pages]
    header, footer = furniture_edges(laid)
    return [
        [
            line
            for line in lines
            if max(run.bottom for run in line) > header and min(run.top for run in line) < footer
        ]
        for _, lines in laid
    ]


def layout(xml: str) -> str:
    pages = body_of(read_runs(xml))
    lines = [line for page in pages for line in page]
    if not lines:
        raise ValueError("pdftohtml found no text in the PDF")
    margin = Counter(line[0].left for line in lines).most_common(1)[0][0]
    runs = [run for line in lines for run in line if len(run.text.strip()) >= 3]
    code = [run for run in runs if run.kind == "code"]
    width = statistics.median(run.width / len(run.text) for run in code or runs)
    out: list[str] = []
    for page in pages:
        bottom = None
        for line in page:
            tallest = max(line, key=lambda run: run.height)
            if bottom is not None and min(run.top for run in line) - bottom > tallest.height / 2:
                out.append("")
            out.append(line_text(line, margin, width))
            bottom = max(run.bottom for run in line)
        out.append(PAGE_BREAK)
    return "\n".join(out) + "\n"


def pdf_reader(pdf: Path, folder: str) -> list[str]:
    if shutil.which("pdftohtml"):
        return ["pdftohtml"]
    return ["docker", "run", "--rm", "--volume", f"{pdf}:{pdf}:ro",
            "--volume", f"{folder}:{folder}", "deltahdl-tools", "pdftohtml"]


def extracted(pdf: Path) -> str:
    with tempfile.TemporaryDirectory() as folder:
        base = Path(folder) / "standard"
        subprocess.run(
            [*pdf_reader(pdf, folder), "-xml", "-i", "-enc", "UTF-8", str(pdf), str(base)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        return base.with_suffix(".xml").read_text(encoding="utf-8")


def ensure_text(doc: str) -> Path:
    path = text_path(doc)
    if path.is_file() and path.stat().st_mtime >= DOCS[doc].stat().st_mtime:
        return path
    xml = extracted(DOCS[doc])
    CACHE.mkdir(parents=True, exist_ok=True)
    partial = path.with_name(path.name + ".partial")
    partial.write_text(layout(xml), encoding="utf-8")
    partial.replace(path)
    return path


def read_lines(doc: str) -> list[str]:
    return ensure_text(doc).read_text(encoding="utf-8").split("\n")


def page_numbers(lines: list[str]) -> list[int]:
    numbers, page = [], 1
    for line in lines:
        numbers.append(page)
        page += line == PAGE_BREAK
    return numbers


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
    lines = read_lines(doc)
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
    text, path = ensure_text(doc), index_path(doc)
    if path.is_file() and path.stat().st_mtime >= text.stat().st_mtime:
        clauses: dict[str, Entry] = json.loads(path.read_text())
        return clauses
    return build_index(doc)


def normalize(clause: str) -> str:
    clause = clause.strip().lstrip("§").rstrip(".")
    found = re.fullmatch(r"Annex\s+([A-Z])", clause)
    return found.group(1) if found else clause


def own_lines(doc: str, entry: Entry) -> list[tuple[str, int]]:
    lines = read_lines(doc)
    pages = page_numbers(lines)[entry["start"] : entry["end"]]
    kept = [
        (line.rstrip()[4:] if line.startswith("    ") else line.rstrip(), page)
        for line, page in zip(lines[entry["start"] : entry["end"]], pages)
        if line != PAGE_BREAK
    ]
    while kept and not kept[-1][0].strip():
        kept.pop()
    squeezed: list[tuple[str, int]] = []
    blank = False
    for line, page in kept:
        if not line.strip():
            if not blank:
                squeezed.append(("", page))
            blank = True
            continue
        squeezed.append((line, page))
        blank = False
    return squeezed


def source_of(doc: str, chunk: list[tuple[str, int]]) -> str:
    first, last = chunk[0][1], chunk[-1][1]
    pages = f"PDF page {first}" if first == last else f"PDF pages {first}-{last}"
    return (
        f"--- read from {pages} of {DOCS[doc]}: `x` is boldface red or constant-width there,"
        " ^x raised, _x lowered"
    )


def parts_of(lines: list[Any]) -> list[list[Any]]:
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
        chunk = chunks[part - 1]
        print(f"=== IEEE {doc} §{clause} {entry['title']} (part {part} of {len(chunks)})")
        print("\n".join(line for line, _ in chunk))
        print(source_of(doc, chunk))
        shown = len(chunk)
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
    for number, line in enumerate(read_lines(doc)):
        if line != PAGE_BREAK and regex.search(line):
            clause = clause_at(index, number)
            if clause is not None:
                print(f"§{clause}: {line.strip()}")
    return 0


def parent_of(clause: str) -> str:
    return clause.rpartition(".")[0]


def ancestors(clause: str) -> list[str]:
    above = parent_of(clause)
    return [above, *ancestors(above)] if above else []


def clause_texts(doc: str, index: Mapping[str, Entry]) -> dict[str, str]:
    lines = read_lines(doc)
    return {
        clause: " ".join(
            line.strip() for line in lines[entry["start"] : entry["end"]] if line != PAGE_BREAK
        )
        for clause, entry in index.items()
    }


def named_in(text: str, index: Mapping[str, Entry]) -> set[str]:
    found = REFERENCE.finditer(CODE_SPAN.sub("", text))
    return {reference.group(1) or reference.group(2) for reference in found} & index.keys()


def relations(
    index: Mapping[str, Entry], texts: Mapping[str, str], asked: list[str], terms: list[str]
) -> dict[str, str]:
    names = {clause: named_in(text, index) for clause, text in texts.items()}
    held = {
        clause: sum(bool(re.search(term, text, re.I)) for term in terms)
        for clause, text in texts.items()
    }
    found = dict.fromkeys(asked, "asked about")
    for clause in asked:
        above = parent_of(clause)
        family = (parent_of(above) or above) + "."
        for relation, others in {
            f"above §{clause}": ancestors(clause),
            f"below §{clause}": index[clause]["children"],
            f"named by §{clause}": names[clause],
            f"names §{clause}": [other for other in index if clause in names[other]],
            f"names §{above}, above §{clause}": [
                other for other in index if held[other] and above in names[other]
            ],
            f"sister of §{clause} holding a term": [
                other for other in index if above and held[other] and parent_of(other) == above
            ],
            f"cousin of §{clause} holding a term": [
                other for other in index if above and held[other] and other.startswith(family)
            ],
        }.items():
            for other in others:
                found.setdefault(other, relation)
    for other in index:
        if held[other] == len(terms):
            found.setdefault(other, "holds every term")
    return {clause: found[clause] for clause in index if clause in found}


def related(doc: str, clauses: Iterable[str], terms: list[str]) -> int:
    index = load_index(doc)
    asked = list(dict.fromkeys(normalize(raw) for raw in clauses))
    texts = clause_texts(doc, index)
    wrong = [f"§{clause}: no such clause in IEEE {doc}" for clause in asked if clause not in index]
    wrong += [
        f"'{term}': no clause of IEEE {doc} holds it"
        for term in terms
        if not any(re.search(term, text, re.I) for text in texts.values())
    ]
    if wrong:
        print(f"{'; '.join(wrong)}; nothing is listed.", file=sys.stderr)
        return 1
    found = relations(index, texts, asked, terms)
    print(f"=== IEEE {doc}: {len(found)} clauses to show whole and answer for")
    for clause, relation in found.items():
        print(f"§{clause} {index[clause]['title']} ({relation})")
    above = {parent_of(clause) for clause in asked} - {""}
    left = [
        f"§{clause} {entry['title']}"
        for clause, entry in index.items()
        if clause not in found and parent_of(clause) in above
    ]
    if left:
        print(f"--- sisters holding no term, to weigh by their titles: {'; '.join(left)}")
    print(RELATED_MARKER.format(doc=doc, asked=",".join(asked), need=",".join(found)))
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
    surrounding = sub.add_parser("related")
    surrounding.add_argument("clauses", nargs="+")
    surrounding.add_argument("--term", action="append", default=[], dest="terms")
    declared = sub.add_parser("work")
    declared.add_argument("clauses", nargs="*")
    declared.add_argument("--none", metavar="REASON")
    declared.add_argument("--for", metavar="NAME", action="append", default=[], dest="purposes")
    sub.add_parser("index")
    args = parser.parse_args()
    if args.command == "show":
        return show(args.doc, args.clauses, args.part)
    if args.command == "search":
        return search(args.doc, args.pattern)
    if args.command == "related":
        if len(set(args.terms)) < 2:
            parser.error("related needs two --term or more, one for each thing the question joins")
        return related(args.doc, args.clauses, args.terms)
    if args.command == "work":
        for purpose in args.purposes:
            print(f"The next change is for {purpose}.")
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
