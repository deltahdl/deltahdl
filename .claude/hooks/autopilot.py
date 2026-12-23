import argparse
import json
import re
import subprocess
import sys
import time
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import Any

import red_runs
import rules

State = rules.Event
Held = dict[str, list[str]]

STATE_NAME = "autopilot.json"
TERMINAL = {"completed", "failed", "killed", "stopped", "cancelled", "canceled", "error"}
WAITING_LABELS = {rules.DECISION_LABEL}
RETRY_DELAYS = (2, 4, 8, 16, 32)
END_CHECK_BUDGET = 100
ITEM_NUMBER = re.compile(r"#(\d+)$")
END_CHECK_ERRORS = (
    subprocess.CalledProcessError,
    subprocess.TimeoutExpired,
    OSError,
    ValueError,
    KeyError,
)

GROUPING = (
    "Before solving, choose what to work next: the first listed issue, then each listed issue whose"
    " fix goes through code already in hand or shares its source or test files, since one trace"
    " covers them, then the rest in list order. No subclause or clause label bounds this, so"
    " where the list shows one clause at a time, trace on into the clauses it will show next,"
    " leaving out a clause with an open Reconcile issue. A finding no open issue lists is filed as"
    " an issue as soon as it is made, and its issue goes first in what is worked next, whatever"
    " code its fix goes through. One that needs a person's decision is labelled 'needs decision'"
    " with every other label it needs, once the research the hooks ask for shows that the standard"
    " leaves it open, and is not worked. A listed issue held up by one labelled so whose body has"
    f" no section '{rules.RESEARCH_HEADING}' is worked by researching that one first."
)
PUSHING = (
    "Each issue's work, a finding's included, goes in commits of its own naming it with Refs #N."
    " Once the last push's run is judged by .claude/scripts/judge_run.py, how the commits made"
    " since are divided into pushes is yours to judge: a push may hold part of an issue or several"
    " of them, but each starts a CI run that can take an hour, so let finished work go out"
    " together. No batch of coverage gaps is begun until a run passes every job but"
    " assert-coverage-unit-tests and assert-coverage-integration-tests, and every issue that should"
    " be closed is. A push of a batch then"
    f" closes at least {rules.LEAST_GAPS} of them, or all that are left when fewer are."
    " Any of them will do, in any order: pick ones that go together and trace them together. When"
    " the verdict lists"
    " failures, the list waits: fixing the code so that CI passes is the sole job until a verdict"
    " lists none, each commit naming the failure it fixes as the verdict writes it. Close each"
    " finished issue once a clean run shows it. While CI runs work on issues alone: start the judge"
    " in the background, read, file, update and close issues, end the turn once none can be worked,"
    " and take the rest up again when its notification arrives."
)
FINDINGS = (
    "First fix and push every finding push_state.md still lists, filing an issue for any that has"
    " none; leave only one labelled 'needs decision'."
)
RECONCILE = (
    "Work each Reconcile issue first, fixing what its reading finds, as the autopilot skill's"
    " section on Reconcile issues says."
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


def gh(arguments: Sequence[str], deadline: float | None = None) -> str:
    command = ["gh", *arguments]
    timeout = None if deadline is None else deadline - time.monotonic()
    if timeout is not None and timeout <= 0:
        raise subprocess.TimeoutExpired(command, 0)
    return subprocess.run(
        command, capture_output=True, text=True, check=True, timeout=timeout
    ).stdout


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


def group_left(state: State, deadline: float | None = None) -> list[str]:
    left = []
    skip = set(state.get("skip_labels", []))
    for number in state["group"]:
        info = json.loads(gh(["issue", "view", str(number), "--json", "state,labels"], deadline))
        labels = {label["name"] for label in info["labels"]}
        if info["state"] != "CLOSED" and not labels & skip:
            left.append(f"#{number}")
    return left


def list_left(state: State, deadline: float | None = None) -> list[str]:
    output = gh(state["list_command"], deadline).strip()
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


def remaining(state: State, deadline: float | None = None) -> list[str]:
    if state.get("group"):
        return group_left(state, deadline)
    return list_left(state, deadline)


def researched(entry: dict[str, Any]) -> bool:
    return rules.DECISION_LABEL not in entry["labels"] or rules.RESEARCH_HEADING in (
        entry["body"] or ""
    )


def blockers(number: str, waiting: set[str], deadline: float | None = None) -> list[str]:
    listing = json.loads(
        gh(
            [
                "api",
                f"repos/{{owner}}/{{repo}}/issues/{number}/dependencies/blocked_by",
                "--jq",
                "[.[] | {number, state, labels: [.labels[].name], body}]",
            ],
            deadline,
        )
    )
    return [
        f"#{entry['number']}"
        for entry in listing
        if entry["state"] == "open" and set(entry["labels"]) & waiting and researched(entry)
    ]


def held_for_a_person(state: State, left: Iterable[str], deadline: float | None = None) -> Held:
    waiting = WAITING_LABELS | set(state.get("skip_labels", []))
    held: Held = {}
    for item in left:
        number = ITEM_NUMBER.search(item)
        if number is None:
            raise ValueError(f"the work-left item {item!r} names no issue number")
        found = blockers(number.group(1), waiting, deadline)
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


def block(reason: str) -> None:
    print(json.dumps({"decision": "block", "reason": reason}))


def describe(error: Exception) -> str:
    if isinstance(error, subprocess.CalledProcessError):
        detail = (error.stderr or "").strip() or f"exit status {error.returncode}"
        return f"{' '.join(error.cmd)}: {detail}"
    if isinstance(error, subprocess.TimeoutExpired):
        return (
            f"{' '.join(error.cmd)}: no answer before the end check's {END_CHECK_BUDGET}-second"
            " budget ran out"
        )
    return f"{type(error).__name__}: {error}"


class EndCheckFailed(Exception):
    def __init__(self, attempts: int, error: Exception) -> None:
        super().__init__(
            f"{attempts} {'try' if attempts == 1 else 'tries'}; the last failed with"
            f" {describe(error)}"
        )


def end_check(state: State, deadline: float) -> tuple[list[str], Held]:
    left = remaining(state, deadline)
    return left, (held_for_a_person(state, left, deadline) if left else {})


def end_check_with_retries(state: State) -> tuple[list[str], Held]:
    deadline = time.monotonic() + END_CHECK_BUDGET
    delays = list(RETRY_DELAYS)
    while True:
        try:
            return end_check(state, deadline)
        except END_CHECK_ERRORS as error:
            if not delays or time.monotonic() + delays[0] >= deadline:
                raise EndCheckFailed(len(RETRY_DELAYS) - len(delays) + 1, error) from error
        time.sleep(delays.pop(0))


def ci_fails(root: Path, state: State) -> bool:
    try:
        job = red_runs.sole_job(root, skipped(state))
    except red_runs.Unreadable as error:
        print(
            json.dumps({
                "systemMessage": (
                    f"Autopilot cannot read what the last verdict of judge_run.py listed ({error}),"
                    " so it cannot tell whether CI passes. The turn ends here rather than looping;"
                    f" {red_runs.record_path(root)} has to be mended by hand."
                )
            })
        )
        return True
    if job is not None:
        block(f"Autopilot's list waits. {job} Continue with the next step now.")
    return job is not None


def hook_stop() -> None:
    data = json.load(sys.stdin)
    scratch = data.get("scratchpad_dir")
    state = load(scratch)
    if state is None or red_runs.running(rules.project_dir(data)):
        return
    tasks = data.get("background_tasks")
    if not isinstance(tasks, list) or not all(
        isinstance(task, dict) and isinstance(task.get("status"), str) for task in tasks
    ):
        print(
            json.dumps({
                "systemMessage": (
                    "Autopilot's Stop hook cannot tell whether a background command runs: the"
                    f" event's background_tasks is {json.dumps(tasks)[:200]}, not a list of tasks"
                    " that each carry a status. Claude Code leaves the field out when it cannot"
                    " reach its task registry. The turn ends here rather than looping; the check"
                    " runs again at the end of the next turn."
                )
            })
        )
        return
    root = rules.project_dir(data)
    if any(task["status"].lower() not in TERMINAL for task in tasks) or ci_fails(root, state):
        return
    try:
        left, held = end_check_with_retries(state)
    except EndCheckFailed as failure:
        print(
            json.dumps({
                "systemMessage": (
                    f"Autopilot's end check failed after {failure}. The turn ends here rather than"
                    " looping. Autopilot stays on, and the check runs again at the end of the next"
                    " turn, whether the continue reminder or you start it."
                )
            })
        )
        return
    waiting = red_runs.left_out(red_runs.record_path(root), skipped(state))
    told = f"{waiting} Name them in the report, since CI fails until each is decided."
    told = told if waiting else ""
    if held:
        state_path(scratch).unlink(missing_ok=True)
        waits = "; ".join(f"{item} blocked by {', '.join(by)}" for item, by in held.items())
        block(
            f"Autopilot ({state['form']}) has stopped: every issue left waits on a person"
            f" ({waits}). It takes on no new issue. {rules.REMINDER_OFF_RULES} {FINDINGS} Then"
            " report what the run finished and what each issue it left open waits on, and wait for"
            f" the user.{told}"
        )
        return
    if left:
        shown = ", ".join(left[:12]) + (" …" if len(left) > 12 else "")
        block(
            f"Autopilot ({state['form']}) has work left: {shown}. {state['loop']} Continue with the"
            " next step now."
        )
        return
    state_path(scratch).unlink(missing_ok=True)
    block(
        f"Autopilot ({state['form']}) is finished: nothing it covers is left open. It takes on no"
        f" new issue. {rules.REMINDER_OFF_RULES} {FINDINGS} Then report what the run finished and"
        f" what it left open, and wait for the user.{told}"
    )


def main() -> None:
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
    needed = {"byissue": "issue", "byissuefloor": "floor", "bylabel": "label"}.get(
        getattr(args, "form", ""), None
    )
    if needed and getattr(args, needed) is None:
        parser.error(f"--form {args.form} needs --{needed}")
    args.handler(args)


if __name__ == "__main__":
    main()
