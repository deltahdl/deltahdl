import argparse
import hashlib
import json
import re
import sys
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import Any

import citations
import rules

Entry = dict[str, Any]

READER = "lrm-reader"
SESSION = "session"
OPEN = "open"
FOLDER = "readings"
LEDGER = "readings.jsonl"
NOTE = re.compile(r"^// (?:Requires: |Shown by |Left open to #).*\n?", re.MULTILINE)
REQUIRES = re.compile(r"^// Requires: (.+)$", re.MULTILINE)
ERRORS = re.compile(r"errors at (\d+(?:\+\d+)*(?:, \d+(?:\+\d+)*)*)")
READING = re.compile(r"^\[design-reading (\{.*\})\]$", re.MULTILINE)
RECORDED = "Your reading of {key} is recorded."
ANSWERED = "You have read {key} already, and your first reading stands."
NOT_SHOWN = (
    "Your reading of {key} is not recorded: these clauses it cites were not shown whole to you:"
    " {clauses}. Show each with python3 .claude/scripts/lrm.py show, hold the design against its"
    " sentences, and give the reading again."
)


def outcome(text: str) -> str:
    said = text.strip()
    kind, _, printed = said.partition(" ")
    if kind == "prints":
        lines = str(json.loads(printed)).rstrip().split("\n")
        return f"prints {json.dumps('\n'.join(line.rstrip() for line in lines))}"
    if errors := ERRORS.fullmatch(said):
        places = {tuple(sorted(set(map(int, at.split("+"))))) for at in errors[1].split(", ")}
        return f"errors at {', '.join('+'.join(map(str, lines)) for lines in sorted(places))}"
    if said not in (OPEN, "accepted"):
        raise ValueError(f"{said!r} is no outcome")
    return said


def text_of(path: Path) -> str:
    return path.read_text(encoding="utf-8", errors="surrogateescape")


def stripped(text: str) -> str:
    return NOTE.sub("", text)


def key_of(text: str) -> str:
    return hashlib.sha256(stripped(text).encode("utf-8", "surrogateescape")).hexdigest()[:16]


def folder(scratch: Path) -> Path:
    return scratch / FOLDER


def entries(scratch: Path) -> dict[str, list[Entry]]:
    place, found = scratch / LEDGER, dict[str, list[Entry]]()
    for line in place.read_text().splitlines() if place.is_file() else ():
        entry = json.loads(line)
        found.setdefault(entry["key"], []).append(entry)
    return found


def note(scratch: Path, entry: Entry) -> None:
    with (scratch / LEDGER).open("a") as ledger:
        ledger.write(f"{json.dumps(entry)}\n")


def agreed(told: Sequence[Entry], text: str) -> str | None:
    handed = [at for at, entry in enumerate(told) if entry["by"] == SESSION]
    if not handed or REQUIRES.findall(text) != [told[handed[-1]]["said"]]:
        return None
    mine = str(told[handed[-1]]["outcome"])
    readings = [entry["outcome"] for entry in told if entry["by"] != SESSION]
    since = [entry["outcome"] for entry in told[handed[-1] + 1:]]
    return mine if mine in since and 2 * readings.count(mine) > len(readings) else None


def hand(scratch: Path, designs: Iterable[Path]) -> None:
    known = entries(scratch)
    folder(scratch).mkdir(exist_ok=True)
    for design in designs:
        text = text_of(design)
        said = REQUIRES.findall(text)
        if len(said) != 1:
            sys.exit(f"{design} does not say in one line '// Requires: ' what the clauses require")
        key = key_of(text)
        before = [each["said"] for each in known.get(key, []) if each["by"] == SESSION]
        if before[-1:] != said:
            note(scratch, {"key": key, "by": SESSION, "said": said[0], "outcome": outcome(said[0])})
        copy = folder(scratch) / f"{key}.sv"
        copy.write_text(stripped(text), encoding="utf-8", errors="surrogateescape")
        print(copy)


def read(design: Path, answer: str, clauses: Iterable[str]) -> None:
    if key_of(text_of(design)) != design.stem:
        sys.exit(f"{design} is no design that was handed to a reader")
    reading = {"key": design.stem, "outcome": answer, "clauses": list(clauses)}
    print(f"[design-reading {json.dumps(reading)}]")


def recorded(scratch: Path, agent: str, shown: set[citations.Clause], reading: Entry) -> str:
    key = reading["key"]
    unread = {(citations.DEFAULT_DOC, clause) for clause in reading["clauses"]} - shown
    if unread:
        return NOT_SHOWN.format(key=key, clauses=citations.listed(unread))
    if any(entry["by"] == agent for entry in entries(scratch).get(key, [])):
        return ANSWERED.format(key=key)
    note(scratch, {**reading, "by": agent})
    return RECORDED.format(key=key)


def hook_record() -> None:
    data = rules.read_input()
    if data.get("agent_type") != READER:
        return
    scratch, agent = Path(data["scratchpad_dir"]), str(data["agent_id"])
    output = citations.output_of(data)
    own = {**data, "scratchpad_dir": str(folder(scratch) / agent)}
    notes = citations.record(own, output)
    shown = citations.session_clauses(own)
    notes += [
        recorded(scratch, agent, shown, json.loads(told)) for told in READING.findall(output)
    ]
    if notes:
        rules.emit_context("PostToolUse", notes)


def main() -> None:
    parser = argparse.ArgumentParser()
    actions = parser.add_subparsers(dest="action", required=True)
    handing = actions.add_parser("hand")
    handing.add_argument("--scratch", type=Path, required=True)
    handing.add_argument("designs", type=Path, nargs="+")
    reading = actions.add_parser("read")
    reading.add_argument("design", type=Path)
    reading.add_argument("outcome", type=outcome)
    reading.add_argument("--clause", action="append", required=True, dest="clauses")
    actions.add_parser("hook-record")
    given = parser.parse_args()
    if given.action == "hand":
        hand(given.scratch, given.designs)
    elif given.action == "read":
        read(given.design, given.outcome, given.clauses)
    else:
        hook_record()


if __name__ == "__main__":
    main()
