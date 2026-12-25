import json
import re
import sys
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import Any

import rules

Clause = tuple[str, str]
Entry = tuple[str, str | None, set[int], str]

LRM_SCRIPT = "python3 .claude/scripts/lrm.py"
CACHE = Path.home() / ".cache" / "deltahdl-lrm"
LEDGER = "lrm_read.txt"
SESSION_LEDGER = "lrm_shown.txt"
WORK = "lrm_work.json"
CHANGE_SCOPE = ("src/", "test/src/", "lib/cpp/")
SHOWN_LIMIT = 25000
DEFAULT_DOC = "1800-2023"
UVM_DOC = "1800.2-2020"
UVM_BEFORE = re.compile(r"(?:\b1800\.2(?:-2020)?|\bUVM)\s*$")
CITE_FORM = (
    "A plain § citation means IEEE 1800-2023; a 1800.2-2020 clause is cited as 1800.2-2020 §N or"
    " UVM §N."
)
MARKER = re.compile(r"^\[lrm-read (\S+) (\S+) part (\d+)/(\d+) lines (\d+)\]$", re.M)
WORK_MARKER = re.compile(r"^\[lrm-work (\S+) (\S+)\]$", re.M)
NONE_MARKER = re.compile(r"^\[lrm-work-none\] (.+)$", re.M)
NO_CLAUSE_LINE = re.compile(r"^No clause: (.+)$", re.M)
SECTION = re.compile(r"§\s?((?:\d+|[A-Z])(?:\.\d+)*)")
ANNEX = re.compile(r"\bAnnex ([A-Z](?:\.\d+)*)\b")
BARE = re.compile(
    r"(?:\(|\b(?:under|per|see|in|of|by|from|and|or|subclause|clause)\s+)"
    r"(\d{1,2}(?:\.\d{1,3}){1,4})(?![\d.]*\d)",
    re.I,
)
SUBCLAUSE_ARG = re.compile(r'Subclause\("([^"]+)"\)')
NORMATIVE = re.compile(
    r"\b(shall|illegal|legal|forbids?|forbidden|permits?|permitted|is an error|mandatory|"
    r"the (?:standard|LRM)(?!-)|IEEE 1800)\b",
    re.I,
)
SENTENCE_END = re.compile(r"(?<=[.!?])\s+|\n\s*(?:[-*]|\d+\.)\s+|\n{2,}")
CODE_SPAN = re.compile(r"`[^`\n]*`")
BLOCK_END = re.compile(r"\n\s*\n|\n(?=\s*(?:[-*]|\d+\.)\s)")
SUBJECT = re.compile(
    r"\bdeltahdl\b|`[^`\n]*`|\b[A-Z]\w+\.(?:DISABLED_)?[A-Z]\w+\b|\bsrc/|\btest/", re.I
)
BEHAVIOUR = re.compile(
    r"\b(?:fails?|failed|failing|pass(?:es|ed)|prints?|printed|reads?|gives?|gave|returns?|"
    r"returned|expected|due|taken as|takes?|treats?|treated|ignores?|ignored|accepts?|accepted|"
    r"rejects?|rejected|refuses?|refused|reports?|reported|stores?|stored|fills?|filled|copies|"
    r"copied|places?|placed|pads?|padded|drops?|dropped|evaluates?|evaluated|expands?|expanded|"
    r"appends?|appended|matches|matched|keeps?|kept|leaves|creates?|created|writes?|wrote|finds?|"
    r"found|resolves?|resolved|sets?|holds?|held|lands?|looks?|looked|uses?|used|binds?|bound|"
    r"records?|recorded|registers?|registered|checks?|checked|counts?|counted|assigns?|assigned|"
    r"builds?|built|walks?|walked|expects?)\b",
    re.I,
)
REQUIREMENT = re.compile(
    r"\b(?:requires?|required|requiring|forbids?|forbidden|allows?|allowed|permits?|permitted|"
    r"demands?|asks? for|says?|states?|defines?|makes?|bars?|is due|are due)\b",
    re.I,
)
VERDICT = re.compile(
    r"\b(?:meets?|met|breaks?|broke|broken|violates?|violated|conforms?|conformed|"
    r"satisf(?:y|ies|ied)|contrary|goes against|went against|go against|untested|to be seen)\b"
    r"|\bas (?:§\s?[\w.]+|it|that clause|the clause|the subclause) "
    r"(?:requires|asks for|allows|permits)\b"
    r"|\b(?:where|while|whereas|instead of)\b[^.]{0,160}"
    r"\b(?:requires?|forbids?|allows?|is due|are due)\b",
    re.I,
)
STANDARD_SUBJECT = re.compile(r"^(?:[-*]\s+|\d+\.\s+)?(?:\*\*)?\s*(?:§|Annex [A-Z]|IEEE 1800)")
DELTAHDL_SUBJECT = re.compile(r"\bdeltahdl\b|\b[A-Z]\w+\.(?:DISABLED_)?[A-Z]\w+\b|\bsrc/|\btest/")
CLAUSE_REF = r"(?:§\s?(?:\d+|[A-Z])(?:\.\d+)*|Annex [A-Z](?:\.\d+)*)(?:\s*\([a-z]\))?"
LABEL = re.compile(
    rf"^(?:[-*]\s+|\d+\.\s+)?(?:\*\*)?\s*{CLAUSE_REF}"
    rf"(?:\s*(?:,|and|&)\s*(?:{CLAUSE_REF}|[\d.]+(?:\s*\([a-z]\))?))*"
    r"\s*(?:\*\*)?\s*:"
)
TOOLING = re.compile(
    r"\.claude/|\bhooks?\b|\bmemor(?:y|ies)\b|\breminders?\b|\bcron\b|task list|judge_run|"
    r"push_state|lrm\.py|settings\.json|"
    r"clang-tidy|clang-format|llvm-cov|include-cleaner|coverage gate",
    re.I,
)


def ledger_path(data: rules.Event) -> Path | None:
    stamps = rules.stamp_dir(data)
    return stamps / LEDGER if stamps is not None else None


def known_clauses() -> dict[str, set[str]]:
    known: dict[str, set[str]] = {}
    for path in CACHE.glob("*.index.json"):
        known[path.name.removesuffix(".index.json")] = set(json.loads(path.read_text()))
    return known


def session_path(data: rules.Event) -> Path | None:
    scratch = rules.scratch_dir(data)
    return scratch / SESSION_LEDGER if scratch is not None else None


def read_clauses(data: rules.Event) -> set[Clause]:
    return listed_whole(ledger_path(data))


def session_clauses(data: rules.Event) -> set[Clause]:
    return listed_whole(session_path(data))


def listed_whole(path: Path | None) -> set[Clause]:
    if path is None or not path.is_file():
        return set()
    parts: dict[tuple[str, str, int], set[int]] = {}
    for line in path.read_text().splitlines():
        fields = line.split()
        if len(fields) == 4:
            parts.setdefault((fields[0], fields[1], int(fields[3])), set()).add(int(fields[2]))
    return {
        (doc, clause)
        for (doc, clause, total), seen in parts.items()
        if seen >= set(range(1, total + 1))
    }


def shown_whole(lines: Sequence[str], marker: Sequence[str]) -> bool:
    doc, clause, part, total, count = marker
    end = lines.index(f"[lrm-read {doc} {clause} part {part}/{total} lines {count}]")
    header = f"=== IEEE {doc} §{clause} "
    starts = [
        n
        for n in range(end)
        if lines[n].startswith(header) and f"(part {part} of {total})" in lines[n]
    ]
    return bool(starts) and end - starts[-1] - 1 >= int(count)


def record(data: rules.Event, output: str) -> list[str]:
    paths = [path for path in (ledger_path(data), session_path(data)) if path is not None]
    found = MARKER.findall(output)
    if not paths or not found:
        return []
    if len(output) > SHOWN_LIMIT:
        return [
            "That lrm.py output was too long to be shown whole, so no clause in it counts as read: "
            "show one clause, or one part, per call."
        ]
    lines = output.splitlines()
    whole = [marker for marker in found if shown_whole(lines, marker)]
    for path in paths:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("a") as ledger:
            ledger.writelines(
                f"{doc} {clause} {part} {total}\n" for doc, clause, part, total, _ in whole
            )
    if len(whole) < len(found):
        return [
            "Part of that lrm.py output was cut, so only the parts shown whole count as read: show"
            " without head, tail or grep."
        ]
    return []


def work_path(data: rules.Event) -> Path | None:
    stamps = rules.stamp_dir(data)
    return stamps / WORK if stamps is not None else None


def work_items(data: rules.Event) -> Any:
    path = work_path(data)
    if path is None or not path.is_file():
        return None
    return json.loads(path.read_text())


def declared(data: rules.Event) -> set[Clause]:
    items = work_items(data)
    if items is None or isinstance(items, dict):
        return set()
    return {(DEFAULT_DOC, item) if isinstance(item, str) else (item[0], item[1]) for item in items}


def none_reason(data: rules.Event) -> str | None:
    items = work_items(data)
    reason: str | None = items.get("none") if isinstance(items, dict) else None
    return reason


def clause_key(clause: str) -> list[int]:
    return [int(part) if part.isdigit() else ord(part) - 1000 for part in clause.split(".")]


def pair_key(pair: Clause) -> tuple[bool, str, list[int]]:
    return (pair[0] != DEFAULT_DOC, pair[0], clause_key(pair[1]))


def named(doc: str, clause: str) -> str:
    return f"§{clause}" if doc == DEFAULT_DOC else f"{doc} §{clause}"


def show_command(doc: str, clause: str) -> str:
    return (
        f"{LRM_SCRIPT} show {clause}"
        if doc == DEFAULT_DOC
        else f"{LRM_SCRIPT} --doc {doc} show {clause}"
    )


def listed(pairs: Iterable[Clause]) -> str:
    return ", ".join(named(doc, clause) for doc, clause in sorted(pairs, key=pair_key))


def record_work(data: rules.Event, output: str) -> list[str]:
    path = work_path(data)
    nothing = NONE_MARKER.findall(output)
    if path is not None and nothing:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps({"none": nothing[-1].strip()}))
        return [
            "Declared that the next change to src/, test/src/ or lib/cpp/ rests on no clause. Its"
            f" commit carries the line 'No clause: {nothing[-1].strip()}', and the commit is"
            " refused unless every difference in it is mechanical: a local rename, a U suffix or"
            " unsigned cast on a bitwise or shift operand, a one-character string becoming a char,"
            " whitespace, an #include line, the removal of a definition or gtest case nothing"
            " names, or the deletion of a whole C++ file nothing kept names, with the build lines"
            " that name it."
        ]
    found = WORK_MARKER.findall(output)
    if path is None or not found:
        return []
    pairs = {(doc, clause) for doc, names in found for clause in names.split(",")}
    unread = pairs - read_clauses(data)
    if unread:
        commands = "; ".join(
            show_command(doc, clause) for doc, clause in sorted(unread, key=pair_key)
        )
        return [
            f"Nothing is declared: {listed(unread)} has not been shown whole from its standard"
            f" since the last compaction. Show it ({commands}), hold the change against its"
            " sentences, then declare again."
        ]
    redeclared = {doc for doc, _ in pairs}
    kept = {pair for pair in declared(data) if pair[0] not in redeclared}
    clauses = sorted(kept | pairs, key=pair_key)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(clauses))
    return [
        f"Declared for the next change to src/, test/src/ or lib/cpp/: {listed(clauses)}. Every"
        " edit there is held against these sentences, and the change's commit cites each of them."
        f" {CITE_FORM}"
    ]


def change_problems(data: rules.Event, label: str) -> list[str]:
    if none_reason(data) is not None:
        return []
    clauses = declared(data)
    if not clauses:
        return [
            f"{label} changes deltahdl, and no clause is declared for the change. Show each clause"
            " it is held "
            f"against with {LRM_SCRIPT} show, check the change against its sentences, then declare"
            " them with "
            f"{LRM_SCRIPT} work <clause> ...; a point the clauses {LRM_SCRIPT} related lists leave"
            " open between them is filed as 'needs decision' and left unchanged. "
            f"A purely mechanical change that rests on no clause is declared with {LRM_SCRIPT} work"
            ' --none "<reason>".'
        ]
    unread = clauses - read_clauses(data)
    if unread:
        return [
            f"{label} changes deltahdl, and the declared {listed(unread)} is no longer shown since"
            " the last compaction: show it again, hold the change against it, and declare again."
        ]
    return []


def uncited_work_problems(data: rules.Event, label: str, text: str) -> list[str]:
    reason = none_reason(data)
    if reason is not None:
        lines = [" ".join(found.split()) for found in NO_CLAUSE_LINE.findall(text)]
        if " ".join(reason.split()) in lines:
            return []
        return [
            f"{label} does not carry the line 'No clause: {reason}', which the no-clause"
            " declaration requires."
        ]
    missing = declared(data) - citations_in(text, bare=True)
    if not missing:
        return []
    return [
        f"{label} does not cite the declared {listed(missing)}: say what the change does under"
        f" each. {CITE_FORM}"
    ]


def clear_work(data: rules.Event) -> None:
    path = work_path(data)
    if path is not None:
        path.unlink(missing_ok=True)


def citations_in(text: str, bare: bool) -> set[Clause]:
    known = known_clauses() if bare else {}
    found = set()
    for pattern in (SECTION, ANNEX, BARE) if bare else (SECTION, ANNEX):
        for match in pattern.finditer(text):
            doc = (
                UVM_DOC
                if UVM_BEFORE.search(text[max(0, match.start() - 24) : match.start()])
                else DEFAULT_DOC
            )
            clause = match.group(1).rstrip(".")
            if pattern is BARE and clause not in known.get(doc, ()):
                continue
            found.add((doc, clause))
    return found


def cited(text: str, bare: bool) -> set[str]:
    return {clause for _, clause in citations_in(text, bare)}


def subclause_ids(clauses: Iterable[str]) -> set[Clause]:
    return {(DEFAULT_DOC, clause) for clause in clauses}


def unread_problems(data: rules.Event, label: str, ids: set[Clause]) -> list[str]:
    if not ids:
        return []
    known = known_clauses()
    read = read_clauses(data)
    problems = []
    for doc, clause in sorted(ids, key=pair_key):
        if doc in known and clause not in known[doc]:
            others = [other for other in sorted(known) if other != doc and clause in known[other]]
            hint = (
                f"IEEE {others[0]} has it: cite it as {named(others[0], clause)} if that is the one"
                " meant."
                if others
                else f"Check the number with {LRM_SCRIPT} search."
            )
            problems.append(
                f"{label} cites {named(doc, clause)}, which IEEE {doc} does not have. {hint}"
            )
        elif (doc, clause) not in read:
            problems.append(
                f"{label} cites {named(doc, clause)}, which has not been shown from IEEE {doc}"
                f" since the last compaction: run {show_command(doc, clause)}, find the sentence"
                f" that says it, and cite that, or drop the claim. {CITE_FORM}"
            )
    return problems


def uncited_problems(label: str, text: str) -> list[str]:
    problems = []
    for sentence in SENTENCE_END.split(CODE_SPAN.sub("", text)):
        sentence = " ".join(sentence.split())
        if NORMATIVE.search(sentence) and not cited(sentence, bare=True):
            problems.append(
                f"{label} states what the standard requires without a clause: '{sentence[:160]}'."
                " Cite the clause whose sentence says it, or, when the clauses lrm.py related lists"
                " do not settle it between them, file the point as 'needs decision'."
            )
    return problems


def behaviour_problems(label: str, text: str) -> list[str]:
    problems = []
    for block in BLOCK_END.split(text):
        block = " ".join(block.split())
        if not block or block.startswith("#"):
            continue
        if LABEL.match(block):
            problems.append(
                f"{label} opens a line with a clause as its label: '{block[:200]}'. A clause number"
                " set beside a claim links nothing: write the comparison, deltahdl does Y, the"
                " subclause requires X, so deltahdl meets or breaks it, or, for a requirement"
                " alone, a sentence whose subject is the clause."
            )
            continue
        if TOOLING.search(block):
            continue
        if STANDARD_SUBJECT.match(block) and not DELTAHDL_SUBJECT.search(block):
            continue
        plain = CODE_SPAN.sub("", block)
        if not (SUBJECT.search(block) and BEHAVIOUR.search(plain)):
            continue
        missing = [
            part
            for part, present in (
                ("the clause that judges it", cited(block, bare=True)),
                ("what that clause requires there", REQUIREMENT.search(plain)),
                ("whether deltahdl meets or breaks it", VERDICT.search(plain)),
            )
            if not present
        ]
        if missing:
            problems.append(
                f"{label} says what deltahdl, a test or a run does without {', '.join(missing)}:"
                f" '{block[:200]}'. Write that paragraph or item as a comparison: deltahdl does Y,"
                " traced or run; the subclause, shown since the last compaction, requires X; so"
                " deltahdl meets it or breaks it, or the case is untested. Where the clauses lrm.py"
                " related lists do not settle it between them, say the standard does not say and"
                " file it as 'needs decision'."
            )
    return problems


def text_problems(data: rules.Event, label: str, text: str) -> list[str]:
    return unread_problems(data, label, citations_in(text, bare=True)) + uncited_problems(
        label, text
    )


def diff_problems(data: rules.Event, entries: Iterable[Entry]) -> list[str]:
    ids: set[str] = set()
    where: dict[str, str] = {}
    for path, _, _, diff in entries:
        if not path.startswith(CHANGE_SCOPE) or not path.endswith((".cpp", ".h")):
            continue
        for line in diff.splitlines():
            if line.startswith("+") and not line.startswith("+++"):
                for clause in SUBCLAUSE_ARG.findall(line):
                    ids.add(clause)
                    where.setdefault(clause, path)
    problems: list[str] = []
    for clause in sorted(ids, key=clause_key):
        problems += unread_problems(
            data, f'{where[clause]} (Subclause("{clause}"))', subclause_ids({clause})
        )
    return problems


def output_of(data: rules.Event) -> str:
    response = data.get("tool_response")
    if isinstance(response, dict):
        return "\n".join(str(response.get(key) or "") for key in ("stdout", "stderr"))
    return response if isinstance(response, str) else json.dumps(response)


def hook_record() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    output = output_of(data)
    declaration = record_work(data, output)
    notes = record(data, output) + declaration
    if declaration and work_items(data) is not None:
        notes += rules.once(data, [rules.CHANGE_RULES, rules.COMMIT_RULES, rules.LRM_RULES])
    if notes:
        rules.emit_context("PostToolUse", notes)


if __name__ == "__main__":
    {"hook-record": hook_record}[sys.argv[1]]()
