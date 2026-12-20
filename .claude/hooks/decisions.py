import json
import re
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from pathlib import Path

import citations
import rules
import shell_reader
from shell_reader import Token

Call = tuple[Sequence[Token], Sequence[Token], Sequence[tuple[Token, Token]]]
Expanded = Callable[[str], set[str]]

RESEARCH = "decision_research.json"
RELATED = re.compile(r"^\[lrm-related (\S+) from (\S+) need (\S+)\]$", re.M)
ANSWERS = re.compile(rf"^{rules.RESEARCH_HEADING}[ \t]*\n(.*?)(?=^## |\Z)", re.M | re.S)
LABELLED = re.compile(rf'(?:^|[,\t"]\s*){rules.DECISION_LABEL}\s*(?:$|[,\t"])', re.M)
SEEN = re.compile(r"\bgh\s+issue\s+(view|list)\b([^;&|\n]*)")
WRITTEN = re.compile(r"\bgh\s+issue\s+(?:create|edit)\b")
LABEL_FIELD = re.compile(rf"labels(?:\[\])?=.*{rules.DECISION_LABEL}", re.S)
NUMBER = re.compile(r"\b\d+\b")
PLAIN_WORD = re.compile(r"[A-Za-z]{2,}")
LEAST_SAID = 4
UNKNOWN = "$"
PUTS_ON = f"This command puts on the label '{rules.DECISION_LABEL}'"
UNREAD_BODY = (
    f"{PUTS_ON} without a body the hook can read: write the whole body to a file in a call of its"
    " own, then pass it with --body-file in the gh issue create or edit that puts the label on."
)
HIDDEN_LABEL = (
    "This command names a label through a variable the hook cannot resolve, and holds"
    f" '{rules.DECISION_LABEL}' somewhere: write the label out where it is put on."
)
OPTIONS = {
    "-l": "label",
    "--label": "label",
    "--add-label": "label",
    "-b": "body",
    "--body": "body",
    "-F": "file",
    "--body-file": "file",
}


def research_path(data: rules.Event) -> Path | None:
    scratch = rules.scratch_dir(data)
    return scratch / RESEARCH if scratch is not None else None


def needed(data: rules.Event) -> set[citations.Clause]:
    path = research_path(data)
    if path is None or not path.is_file():
        return set()
    research = json.loads(path.read_text())
    return {(research["doc"], clause) for clause in research["need"]}


def record(data: rules.Event, output: str) -> list[str]:
    path, found = research_path(data), RELATED.findall(output)
    if path is None or not found:
        return []
    doc, asked, need = found[-1]
    path.write_text(json.dumps({"doc": doc, "asked": asked.split(","), "need": need.split(",")}))
    unread = needed(data) - citations.session_clauses(data)
    left = f"still to be shown whole: {citations.listed(unread)}" if unread else "all shown already"
    return [
        f"This is the research an issue labelled '{rules.DECISION_LABEL}' rests on until related is"
        f" run again; of its {len(needed(data))} clauses, {left}."
    ]


def encounters(data: rules.Event, output: str) -> list[str]:
    seen = SEEN.findall(str((data.get("tool_input") or {}).get("command") or ""))
    if not seen or not LABELLED.search(output) or rules.RESEARCH_HEADING in output:
        return []
    numbers = sorted({number for _, rest in seen for number in NUMBER.findall(rest)})
    if not rules.first_time(data, f"decision-{'-'.join(numbers) or 'list'}"):
        return []
    return [
        f"An issue shown here is labelled '{rules.DECISION_LABEL}', and this output shows no"
        f" section '{rules.RESEARCH_HEADING}' in its body. {rules.DECISION_RULES}"
    ]


def options(words: Iterable[Token]) -> dict[str, list[str]]:
    found: dict[str, list[str]] = {"label": [], "body": [], "file": []}
    stream = iter(words)
    for word in stream:
        name, equals, value = word.partition("=")
        if word in OPTIONS:
            found[OPTIONS[word]].append(next(stream, Token("")))
        elif equals and name in OPTIONS:
            found[OPTIONS[name]].append(value)
        elif word[:2] in OPTIONS:
            found[OPTIONS[word[:2]]].append(word[2:])
    return found


def labels(given: Mapping[str, Iterable[str]], expanded: Expanded) -> set[str]:
    texts = {text for value in given["label"] for text in expanded(value)}
    return {part.strip() for text in texts for part in text.split(",")}


def heredoc(inputs: Iterable[tuple[Token, Token]]) -> str | None:
    return next((word.body for operator, word in inputs if operator in shell_reader.HEREDOCS), None)


def file_text(name: str, folder: Path) -> str | None:
    path = folder / Path(name).expanduser()
    return path.read_text(errors="replace") if path.is_file() else None


def body_of(
    given: Mapping[str, Sequence[str]],
    inputs: Iterable[tuple[Token, Token]],
    folder: Path,
    expanded: Expanded,
) -> str | None:
    if given["body"]:
        return None if UNKNOWN in given["body"][-1] else given["body"][-1]
    if not given["file"]:
        return None
    if given["file"][-1] == "-":
        return heredoc(inputs)
    names = [name for name in sorted(expanded(given["file"][-1])) if UNKNOWN not in name]
    return next(filter(None, (file_text(name, folder) for name in names)), None)


def answered(body: str) -> set[citations.Clause]:
    section = ANSWERS.search(body)
    found: set[citations.Clause] = set()
    for item in citations.BLOCK_END.split(section.group(1)) if section else ():
        said = citations.SECTION.sub("", citations.ANNEX.sub("", item))
        if len(PLAIN_WORD.findall(said)) >= LEAST_SAID:
            found |= citations.citations_in(item, bare=False)
    return found


def body_problems(data: rules.Event, body: str) -> list[str]:
    if citations.NO_CLAUSE_LINE.search(body):
        return []
    need = needed(data)
    if not need:
        return [f"{PUTS_ON}, and no research is recorded for it."]
    found = []
    unread = need - citations.session_clauses(data)
    if unread:
        found.append(
            f"{PUTS_ON}, and of the clauses lrm.py related listed, {citations.listed(unread)} has"
            " not been shown whole in this session: show each, and ask what it says about the"
            " question, alone and beside the others."
        )
    silent = need - answered(body)
    if silent:
        found.append(
            f"The body's section '{rules.RESEARCH_HEADING}' does not say what"
            f" {citations.listed(silent)} gives the question: say it there, or that it gives"
            f" nothing and why, one item for each clause or group of clauses. {citations.CITE_FORM}"
        )
    return found


def call_problems(
    data: rules.Event, command: str, call: Call, written: set[str], expanded: Expanded
) -> list[str]:
    words, _, inputs = call
    program = [Path(word).name for word in words[:1]] + list(words[1:3])
    if program[:2] == ["gh", "api"] and any(LABEL_FIELD.match(word) for word in words):
        return [
            f"{PUTS_ON} with gh api, where no hook sees the issue's body: use gh issue create or gh"
            " issue edit, with the body, instead."
        ]
    if program not in (["gh", "issue", "create"], ["gh", "issue", "edit"]):
        return []
    given = options(words[3:])
    put_on = labels(given, expanded)
    if rules.DECISION_LABEL not in put_on:
        hidden = rules.DECISION_LABEL in command and any(UNKNOWN in label for label in put_on)
        return [HIDDEN_LABEL] if hidden else []
    folder = Path(data.get("cwd") or rules.project_dir(data))
    stale = written & set(given["file"])
    body = None if stale else body_of(given, inputs, folder, expanded)
    return [UNREAD_BODY] if body is None else body_problems(data, body)


def problems(
    data: rules.Event, command: str, calls: Iterable[Call], expanded: Expanded
) -> list[str]:
    written: set[str] = set()
    found: list[str] = []
    for call in calls:
        found += call_problems(data, command, call, written, expanded)
        written |= set(call[1])
    return found


def unread_problems(command: str) -> list[str]:
    if rules.DECISION_LABEL not in command or not WRITTEN.search(command):
        return []
    return [
        f"This command names the label '{rules.DECISION_LABEL}' and holds a quote or a nested"
        " command the hook cannot read: write the issue's body to a file in a call of its own and"
        " pass it with --body-file."
    ]


def hook_post() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    output = citations.output_of(data)
    notes = record(data, output) + encounters(data, output)
    if notes:
        rules.emit_context("PostToolUse", notes)


if __name__ == "__main__":
    {"hook-post": hook_post}[sys.argv[1]]()
