import argparse
import json
import subprocess
import sys
from pathlib import Path

import rules

STATE_NAME = "autopilot.json"
TERMINAL = {"completed", "failed", "killed", "stopped", "cancelled", "canceled", "error"}
WAITING_LABELS = {"needs decision"}

GROUPING = (
    "Before solving, group the listed issues: a group holds the first issue, the other issues of its subclause, "
    "and every issue whose fix goes through code the first issue's fix changes; a finding beyond that is filed, "
    "not joined. Take the first group."
)
PUSHING = (
    "Push one issue at a time, together with the issues whose fixes edit the same function, as soon as its tests "
    "are written; watch each push with .claude/scripts/judge_run.py and push the next only once that run is judged. "
    "Close each finished issue once its run is judged clean."
)
RECONCILE = "Work each Reconcile issue first, by reading and filing only, as the autopilot skill's section on Reconcile issues says."

SUBCLAUSE_JQ = (
    r'map(select(.title | test("^Satisfy IEEE 1800-2023 §([A-Z]|[0-9]+)(\\.[0-9]+)*$")) | '
    r'.subclause = (.title | ltrimstr("Satisfy IEEE 1800-2023 §"))) | '
    r'sort_by((.subclause | split(".") | map(tonumber? // .)), .number) | '
    r'(first.subclause // "" | split(".") | first) as $c | map(select(.subclause | split(".") | first == $c)) | '
    r'.[] | "§\(.subclause) #\(.number)"'
)
CLAUSE_JQ = (
    r'map({number, title, labels: [.labels[].name]}) as $all | ($all | map(select(.labels == []))) as $bare | '
    r'if ($bare | length) > 0 then {label: null, issues: $bare} else first(("IEEE 1800-2023", "IEEE 1800.2-2020", '
    r'"IEEE 1735-2023") as $s | ($all | map(select(.labels | index([$s])))) as $std | ($std | map(.labels[] | '
    r'select(test("^§[0-9]+$")) | ltrimstr("§") | tonumber) | min | if . then "§\(.)" else null end) as $c | '
    r'($std | map(.labels[] | select(test("^Annex [A-Z]$"))) | min) as $a | ($c // $a) as $l | select($l) | '
    r'{standard: $s, label: $l, issues: ($std | map(select(.labels | index([$l]))))}) // null end'
)
ORDER_JQ = (
    r'sort_by((if .labels == [] then 0 elif any(.labels[]; test("^(§[0-9]+|Annex [A-Z])$")) then 1 else 2 end), '
    r'([.labels[] | select(test("^§[0-9]+$")) | ltrimstr("§") | tonumber] | min // 1000), '
    r'([.labels[] | select(test("^Annex [A-Z]$"))] | min // ""), (.title | startswith("Reconcile ") | not), '
    r'([.title | capture("^(§|Annex )(?<s>([A-Z]|[0-9]+)(\\.[0-9]+)*)").s | split(".") | '
    r'map(tonumber? // explode[0])] | first // [1000000]), .number)'
)
FLOOR_JQ = r"map(select(.number > {X}) | {number, title, labels: [.labels[].name]}) | " + ORDER_JQ
LABEL_JQ = r"map({number, title, labels: [.labels[].name]}) | " + ORDER_JQ.replace(
    'if .labels == [] then 0', 'if .labels == ["{L}"] then 0'
)

DESCRIPTIONS = {
    "bysubclause": (
        "The list names the lowest subclause with an open 'Satisfy IEEE 1800-2023 §…' issue, then the other open "
        "subclauses of its clause. Read the issue of every subclause it names and work the group holding the first."
    ),
    "byclause": (
        "The list holds the open issues carrying no label while any does, and otherwise the open issues of the first "
        "standard, in the order IEEE 1800-2023, IEEE 1800.2-2020, IEEE 1735-2023, that carry a clause label, of its "
        "lowest numbered clause, or of its first annex when no numbered clause labels one."
    ),
    "byissuefloor": (
        "The list holds the open issues above #{X}: those with no label first, then by lowest numbered clause and "
        "annex letter, each clause's Reconcile issues ahead of its others and those others in the order of the "
        "subclause their titles begin with. Work them in that order. The issues at or below #{X} are a person's."
    ),
    "bylabel": (
        "The list holds the open issues labelled '{L}', those with no other label first, then ordered as the "
        "byissuefloor form orders them. Work them in that order. Issues without the label are not this loop's work."
    ),
    "byissue": (
        "Work issue #{X}: as a Reconcile issue when it is one, and otherwise as one group holding #{X}, the open issues "
        "of its subclause, and the open issues whose fix goes through code #{X}'s fix changes; a finding beyond that is "
        "filed, not joined. No other issue is this loop's work."
    ),
}


def state_path(scratch):
    return Path(scratch) / STATE_NAME


def load(scratch):
    if scratch is None:
        return None
    path = state_path(scratch)
    if not path.is_file():
        return None
    return json.loads(path.read_text())


def save(scratch, state):
    state_path(scratch).write_text(json.dumps(state, indent=2) + "\n")


def gh(arguments):
    return subprocess.run(["gh", *arguments], capture_output=True, text=True, check=True).stdout


def list_command(form, args):
    fields = "number,title" if form == "bysubclause" and not args.skip_label else "number,title,labels"
    program = {"bysubclause": SUBCLAUSE_JQ, "byclause": CLAUSE_JQ, "byissuefloor": FLOOR_JQ, "bylabel": LABEL_JQ}[form]
    program = program.replace("{X}", str(args.floor or "")).replace("{L}", args.label or "")
    for label in args.skip_label:
        program = f'map(select(all(.labels[]; .name != "{label}"))) | ' + program
    command = ["issue", "list", "--state", "open", "--limit", "10000", "--json", fields, "--jq", program]
    if form == "bylabel":
        command[2:2] = ["--label", args.label]
    return command


def loop_text(form, args):
    number = args.issue if form == "byissue" else args.floor
    parts = [DESCRIPTIONS[form].replace("{X}", str(number or "")).replace("{L}", args.label or "")]
    if form != "byissue":
        parts += [RECONCILE, GROUPING]
    parts.append(PUSHING)
    parts += [f"An issue labelled '{label}' is left to a person, whatever else it carries." for label in args.skip_label]
    if args.no_loop and form != "byissue":
        parts.append(
            "Autopilot has dropped its loop: once the first group is chosen, record it with "
            "python3 .claude/hooks/autopilot.py group, and take no other issue once it is closed."
        )
    return " ".join(parts)


def start(args):
    state = {"form": args.form, "loop": loop_text(args.form, args), "skip_labels": args.skip_label, "no_loop": args.no_loop}
    if args.form == "byissue":
        state["group"] = [args.issue]
    else:
        state["list_command"] = list_command(args.form, args)
    save(args.scratch, state)
    print(json.dumps(state, indent=2))
    print(rules.CONTINUE_RULES.format(scratch=Path(args.scratch)))


def add_group(args):
    state = load(args.scratch)
    if state is None:
        sys.exit("autopilot is not on in this session")
    group = state.get("group", [])
    state["group"] = group + [number for number in args.numbers if number not in group]
    save(args.scratch, state)
    print(json.dumps(state["group"]))


def group_left(state):
    left = []
    skip = set(state.get("skip_labels", []))
    for number in state["group"]:
        info = json.loads(gh(["issue", "view", str(number), "--json", "state,labels"]))
        labels = {label["name"] for label in info["labels"]}
        if info["state"] != "CLOSED" and not labels & skip:
            left.append(f"#{number}")
    return left


def list_left(state):
    output = gh(state["list_command"]).strip()
    try:
        parsed = json.loads(output) if output else None
    except ValueError:
        return output.splitlines()
    if isinstance(parsed, dict):
        parsed = parsed.get("issues") or []
    if isinstance(parsed, list):
        return [f"#{entry['number']}" if isinstance(entry, dict) else str(entry) for entry in parsed]
    return [] if parsed is None else [str(parsed)]


def remaining(state):
    if state.get("group"):
        return group_left(state)
    return list_left(state)


def blockers(number, waiting):
    listing = json.loads(gh(["api", f"repos/{{owner}}/{{repo}}/issues/{number}/dependencies/blocked_by",
                             "--jq", "[.[] | {number, state, labels: [.labels[].name]}]"]) or "[]")
    return [f"#{entry['number']}" for entry in listing if entry["state"] == "open" and set(entry["labels"]) & waiting]


def held_for_a_person(state, left):
    waiting = WAITING_LABELS | set(state.get("skip_labels", []))
    held = {}
    for item in left:
        number = item.lstrip("#")
        if not number.isdigit():
            return {}
        found = blockers(number, waiting)
        if not found:
            return {}
        held[item] = found
    return held


def show(args):
    state = load(args.scratch)
    if state is None:
        print("autopilot is not on in this session")
        return
    print(json.dumps(state, indent=2))
    left = remaining(state)
    print("work left: " + (", ".join(left) or "none"))
    held = held_for_a_person(state, left) if left else {}
    if held:
        print("all of it waits on a person: " + "; ".join(f"{item} blocked by {', '.join(by)}" for item, by in held.items()))


def stop(args):
    state_path(args.scratch).unlink(missing_ok=True)
    print("autopilot is off")
    print(rules.REMINDER_OFF_RULES)


def block(reason):
    print(json.dumps({"decision": "block", "reason": reason}))


def hook_stop():
    try:
        data = json.load(sys.stdin)
    except ValueError:
        return
    scratch = data.get("scratchpad_dir")
    state = load(scratch)
    if state is None:
        return
    if any((task.get("status") or "").lower() not in TERMINAL for task in data.get("background_tasks") or []):
        return
    try:
        left = remaining(state)
        held = held_for_a_person(state, left) if left else {}
    except (subprocess.CalledProcessError, OSError, ValueError, KeyError) as error:
        block(
            f"Autopilot's end check failed ({error}). Run python3 .claude/hooks/autopilot.py show --scratch {scratch}, "
            "then continue with the next step."
        )
        return
    if held:
        return
    if left:
        shown = ", ".join(left[:12]) + (" …" if len(left) > 12 else "")
        block(f"Autopilot ({state['form']}) has work left: {shown}. {state['loop']} Continue with the next step now.")
        return
    state_path(scratch).unlink(missing_ok=True)
    block(
        f"Autopilot ({state['form']}) is finished: nothing it covers is left open. It takes on no new issue. "
        f"{rules.REMINDER_OFF_RULES} Report what the run finished and what it left open, then wait for the user."
    )


def main():
    if sys.argv[1:] == ["hook-stop"]:
        hook_stop()
        return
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
    needed = {"byissue": "issue", "byissuefloor": "floor", "bylabel": "label"}.get(getattr(args, "form", ""), None)
    if needed and getattr(args, needed) is None:
        parser.error(f"--form {args.form} needs --{needed}")
    args.handler(args)


if __name__ == "__main__":
    main()
