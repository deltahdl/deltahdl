import argparse
import json
import re
import subprocess
import sys
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import Any

import rules

State = rules.Event
Held = dict[str, list[str]]

STATE_NAME = "autopilot.json"
WAITING_LABELS = {rules.DECISION_LABEL}
ITEM_NUMBER = re.compile(r"#(\d+)$")

GROUPING = (
    "Before solving, choose what to work next: the first listed issue, then each listed issue whose"
    " fix goes through code already in hand or shares its source or test files, since one trace"
    " covers them, then the rest in list order. That is an order and no group: each issue gets a"
    " task and a push of its own, as .claude/hooks/guard_task.py requires of all but a batch of"
    " coverage gaps. No subclause or clause label bounds this, so"
    " where the list shows one clause at a time, trace on into the clauses it will show next,"
    " leaving out a clause with an open Reconcile issue. What is started comes before all of it:"
    " .claude/hooks/priorities.py refuses work on an issue no commit names while one that commits"
    " name is unfinished. A finding no open issue lists is filed as an issue as soon as it is made,"
    " and waits its turn. One that needs a person's decision is labelled 'needs decision'"
    " with every other label it needs, once the research the hooks ask for shows that the standard"
    " leaves it open, and is not worked. A listed issue held up by one labelled so whose body has"
    f" no section '{rules.RESEARCH_HEADING}' is worked by researching that one first."
)
PUSHING = (
    "Each issue's work, a finding's included, goes in commits of its own naming it with Refs #N."
    " One push finishes one task, which holds one issue unless it is a batch of coverage gaps,"
    " every case the issue listed when its work started with a test, and"
    " .claude/hooks/whole_task.py refuses one that does not. .claude/hooks/push_runs.py refuses one"
    " that would start deltahdl.yml while a run of deltahdl.yml is going, and any other cancels the"
    " unfinished run of each workflow it starts. No batch of coverage gaps is begun until a run"
    " passes every job but assert-coverage-unit-tests and assert-coverage-integration-tests, and"
    " the gaps of issues already started come before any other. A batch then"
    f" works towards {rules.GAP_AIM} of them or more, or all that are left when fewer are, and goes"
    " out with fewer when there is a reason, which the user is told."
    " Any of them will do, in any order: pick ones that go together and trace them together. The"
    " issues of a batch share source files, and a batch that is smaller for"
    " it has its reason. When the verdict lists a failure of any other job, the list waits until"
    " the fixes of those are"
    " pushed, each named as the verdict writes it in the commit that fixes it. Close each"
    " finished issue once a clean run shows it, and never before. The hooks start the judge of each"
    " push. While a run of deltahdl.yml goes on nothing is done at all: bring push_state.md and the"
    " task list up to date before the push, end the turn after it, and take the work up again when"
    " the verdict arrives."
)
RECONCILE = (
    "Work each Reconcile issue first, fixing what its reading finds, as"
    " .claude/skills/autopilot/reconcile.md says."
)

SUBCLAUSE_JQ = (
    r'map(select(.title | test("^Satisfy IEEE 1800-2023 §([A-Z]|[0-9]+)(\\.[0-9]+)*$")) | '
    r'.subclause = (.title | ltrimstr("Satisfy IEEE 1800-2023 §"))) | '
    r'sort_by((.subclause | split(".") | map(tonumber? // .)), .number) | '
    r'(first.subclause // "" | split(".") | first) as $c | map(select(.subclause | split(".") |'
    r" first == $c)) | "
    r'.[] | "§\(.subclause) #\(.number)"'
)
CLAUSE_JQ = (
    r"map({number, title, labels: [.labels[].name]}) as $all | ($all | map(select(.labels == [])))"
    r" as $bare | "
    r'if ($bare | length) > 0 then {label: null, issues: $bare} else first(("IEEE 1800-2023", "IEEE'
    r' 1800.2-2020", '
    r'"IEEE 1735-2023") as $s | ($all | map(select(.labels | index([$s])))) as $std | ($std |'
    r" map(.labels[] | "
    r'select(test("^§[0-9]+$")) | ltrimstr("§") | tonumber) | min | if . then "§\(.)" else null'
    r" end) as $c | "
    r'($std | map(.labels[] | select(test("^Annex [A-Z]$"))) | min) as $a | ($c // $a) as $l |'
    r" select($l) | "
    r"{standard: $s, label: $l, issues: ($std | map(select(.labels | index([$l]))))}) // null end"
)
ORDER_JQ = (
    r'sort_by((if .labels == [] then 0 elif any(.labels[]; test("^(§[0-9]+|Annex [A-Z])$")) then 1'
    r" else 2 end), "
    r'([.labels[] | select(test("^§[0-9]+$")) | ltrimstr("§") | tonumber] | min // 1000), '
    r'([.labels[] | select(test("^Annex [A-Z]$"))] | min // ""), (.title | startswith("Reconcile ")'
    r" | not), "
    r'([.title | capture("^(§|Annex )(?<s>([A-Z]|[0-9]+)(\\.[0-9]+)*)").s | split(".") | '
    r"map(tonumber? // explode[0])] | first // [1000000]), .number)"
)
FLOOR_JQ = r"map(select(.number > {X}) | {number, title, labels: [.labels[].name]}) | " + ORDER_JQ
LABEL_JQ = r"map({number, title, labels: [.labels[].name]}) | " + ORDER_JQ.replace(
    'if .labels == [] then 0', 'if .labels == ["{L}"] then 0'
)
NO_LABEL_JQ = r"map(select(.labels == []) | {number, title, labels}) | " + ORDER_JQ

DESCRIPTIONS = {
    "bysubclause": (
        "The list names the lowest subclause with an open 'Satisfy IEEE 1800-2023 §…' issue, then"
        " the other open subclauses of its clause. Read the issue of every subclause it names and"
        " work the group holding the first."
    ),
    "byclause": (
        "The list holds the open issues carrying no label while any does, and otherwise the open"
        " issues of the first standard, in the order IEEE 1800-2023, IEEE 1800.2-2020, IEEE"
        " 1735-2023, that carry a clause label, of its lowest numbered clause, or of its first"
        " annex when no numbered clause labels one."
    ),
    "byissuefloor": (
        "The list holds the open issues above #{X}: those with no label first, then by lowest"
        " numbered clause and annex letter, each clause's Reconcile issues ahead of its others and"
        " those others in the order of the subclause their titles begin with. Work them in that"
        " order. The issues at or below #{X} are a person's."
    ),
    "bylabel": (
        "The list holds the open issues labelled '{L}', those with no other label first, then"
        " ordered as the byissuefloor form orders them. Work them in that order. Issues without the"
        " label are not this loop's work."
    ),
    "bynolabel": (
        "The list holds the open issues carrying no label, ordered as the byissuefloor form orders"
        " them. Work them in that order. An issue that carries any label is not this loop's work."
    ),
    "byissue": (
        "Work issue #{X}: as a Reconcile issue when it is one, and otherwise as the first issue of"
        " one group. The list that group is chosen from holds the open issues that carry every"
        " label #{X} does, clause labels (§N or Annex X) aside, or no label when #{X} carries none,"
        " ordered as the byissuefloor form orders them. Record each issue chosen with python3"
        " .claude/hooks/autopilot.py group. Once the group is closed, no other issue is this loop's"
        " work."
    ),
}


def state_path(scratch: Path | str) -> Path:
    return Path(scratch) / STATE_NAME


def load(scratch: Path | str | None) -> State | None:
    if scratch is None:
        return None
    path = state_path(scratch)
    if not path.is_file():
        return None
    state: State = json.loads(path.read_text())
    return state


def skipped(state: State | None) -> frozenset[str]:
    return frozenset(state.get("skip_labels", [])) if state is not None else frozenset()


def skipped_in(data: rules.Event) -> frozenset[str]:
    return skipped(load(rules.scratch_dir(data)))


def save(scratch: Path | str, state: State) -> None:
    state_path(scratch).write_text(json.dumps(state, indent=2) + "\n")


def gh(arguments: Sequence[str]) -> str:
    return subprocess.run(["gh", *arguments], capture_output=True, text=True, check=True).stdout


def list_command(form: str, args: argparse.Namespace) -> list[str]:
    fields = (
        "number,title" if form == "bysubclause" and not args.skip_label else "number,title,labels"
    )
    program = {
        "bysubclause": SUBCLAUSE_JQ,
        "byclause": CLAUSE_JQ,
        "byissuefloor": FLOOR_JQ,
        "bylabel": LABEL_JQ,
        "bynolabel": NO_LABEL_JQ,
    }[form]
    program = program.replace("{X}", str(args.floor or "")).replace("{L}", args.label or "")
    for label in args.skip_label:
        program = f'map(select(all(.labels[]; .name != "{label}"))) | ' + program
    command = [
        "issue",
        "list",
        "--state",
        "open",
        "--limit",
        "10000",
        "--json",
        fields,
        "--jq",
        program,
    ]
    if form == "bylabel":
        command[2:2] = ["--label", args.label]
    return command


def loop_text(form: str, args: argparse.Namespace) -> str:
    number = args.issue if form == "byissue" else args.floor
    parts = [DESCRIPTIONS[form].replace("{X}", str(number or "")).replace("{L}", args.label or "")]
    if form != "byissue":
        parts.append(RECONCILE)
    parts += [GROUPING, PUSHING]
    parts += [
        f"An issue labelled '{label}' is left to a person, whatever else it carries."
        for label in args.skip_label
    ]
    if args.no_loop and form != "byissue":
        parts.append(
            "Autopilot has dropped its loop: once the first group is chosen, record it with "
            "python3 .claude/hooks/autopilot.py group, and take no other issue once it is closed."
        )
    return " ".join(parts)


def start(args: argparse.Namespace) -> None:
    state = {
        "form": args.form,
        "loop": loop_text(args.form, args),
        "skip_labels": args.skip_label,
        "no_loop": args.no_loop,
    }
    if args.form == "byissue":
        state["group"] = [args.issue]
    else:
        state["list_command"] = list_command(args.form, args)
    save(args.scratch, state)
    print(json.dumps(state, indent=2))
    print(rules.CONTINUE_RULES.format(scratch=Path(args.scratch)))


def add_group(args: argparse.Namespace) -> None:
    state = load(args.scratch)
    if state is None:
        sys.exit("autopilot is not on in this session")
    group = state.get("group", [])
    state["group"] = group + [number for number in args.numbers if number not in group]
    save(args.scratch, state)
    print(json.dumps(state["group"]))


def group_left(state: State) -> list[str]:
    left = []
    skip = set(state.get("skip_labels", []))
    for number in state["group"]:
        info = json.loads(gh(["issue", "view", str(number), "--json", "state,labels"]))
        labels = {label["name"] for label in info["labels"]}
        if info["state"] != "CLOSED" and not labels & skip:
            left.append(f"#{number}")
    return left


def list_left(state: State) -> list[str]:
    output = gh(state["list_command"]).strip()
    if state["form"] == "bysubclause":
        return output.splitlines()
    parsed = json.loads(output)
    if parsed is None:
        return []
    if isinstance(parsed, dict) and isinstance(parsed.get("issues"), list):
        parsed = parsed["issues"]
    if not isinstance(parsed, list) or not all(
        isinstance(entry, dict) and "number" in entry for entry in parsed
    ):
        raise ValueError(
            f"the {state['form']} list printed {output[:200]!r}, which is not a list of issues"
        )
    return [f"#{entry['number']}" for entry in parsed]


def remaining(state: State) -> list[str]:
    if state.get("group"):
        return group_left(state)
    return list_left(state)


def researched(entry: dict[str, Any]) -> bool:
    return rules.DECISION_LABEL not in entry["labels"] or rules.RESEARCH_HEADING in (
        entry["body"] or ""
    )


def blockers(number: str, waiting: set[str]) -> list[str]:
    listing = json.loads(
        gh([
            "api",
            f"repos/{{owner}}/{{repo}}/issues/{number}/dependencies/blocked_by",
            "--jq",
            "[.[] | {number, state, labels: [.labels[].name], body}]",
        ])
    )
    return [
        f"#{entry['number']}"
        for entry in listing
        if entry["state"] == "open" and set(entry["labels"]) & waiting and researched(entry)
    ]


def held_for_a_person(state: State, left: Iterable[str]) -> Held:
    waiting = WAITING_LABELS | set(state.get("skip_labels", []))
    held: Held = {}
    for item in left:
        number = ITEM_NUMBER.search(item)
        if number is None:
            raise ValueError(f"the work-left item {item!r} names no issue number")
        found = blockers(number.group(1), waiting)
        if not found:
            return {}
        held[item] = found
    return held


def show(args: argparse.Namespace) -> None:
    state = load(args.scratch)
    if state is None:
        print("autopilot is not on in this session")
        return
    print(json.dumps(state, indent=2))
    left = remaining(state)
    print("work left: " + (", ".join(left) or "none"))
    held = held_for_a_person(state, left) if left else {}
    if held:
        print(
            "all of it waits on a person: "
            + "; ".join(f"{item} blocked by {', '.join(by)}" for item, by in held.items())
        )


def stop(args: argparse.Namespace) -> None:
    state_path(args.scratch).unlink(missing_ok=True)
    print("autopilot is off")
    print(rules.REMINDER_OFF_RULES)


def main() -> None:
    parser = argparse.ArgumentParser(prog="autopilot.py")
    commands = parser.add_subparsers(dest="command", required=True)
    begin = commands.add_parser("start")
    begin.add_argument("--scratch", required=True)
    begin.add_argument("--form", required=True, choices=sorted(DESCRIPTIONS))
    begin.add_argument("--issue", type=int)
    begin.add_argument("--floor", type=int)
    begin.add_argument("--label")
    begin.add_argument("--skip-label", action="append", default=[])
    begin.add_argument("--no-loop", action="store_true")
    begin.set_defaults(handler=start)
    grouping = commands.add_parser("group")
    grouping.add_argument("--scratch", required=True)
    grouping.add_argument("numbers", type=int, nargs="+")
    grouping.set_defaults(handler=add_group)
    for name, handler in (("show", show), ("stop", stop)):
        sub = commands.add_parser(name)
        sub.add_argument("--scratch", required=True)
        sub.set_defaults(handler=handler)
    args = parser.parse_args()
    needed = {"byissue": "issue", "byissuefloor": "floor", "bylabel": "label"}.get(
        getattr(args, "form", ""), None
    )
    if needed and getattr(args, needed) is None:
        parser.error(f"--form {args.form} needs --{needed}")
    args.handler(args)


if __name__ == "__main__":
    main()
