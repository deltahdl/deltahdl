import dataclasses
import json
import re
from collections.abc import Iterable, Iterator
from pathlib import Path

import autopilot
import ci_wait
import citations
import commit_files
import guard_bash
import guard_task
import red_runs
import rules
import started_issues

DELTAHDL = "deltahdl"
UNIT = red_runs.EXCEPTED[0]
UNSENT = f"origin/{red_runs.MAIN}..HEAD"
WORKFLOWS = ".github/"
SCOPE = re.compile(
    r"(?<![\w./*-])(?:\./)?((?:src|test/src|lib/cpp)(?:/[^\s\"'`;&|<>(){}:,]*)?)(?![\w.-])"
)
LRM = re.compile(r"\blrm\.py(?:\s+--doc[ =]\S+)?\s+(show|search|related|work)\b")
PURPOSE = "work_for"
NUMBER = re.compile(r"\b\d+\b")
TASK = re.compile(r"\btasks? ?#?(\d+)\b", re.IGNORECASE)
ISSUE = re.compile(
    r"(?:\bissues?[ /]#?|\bgh +issue +\w+ +(?:[^\s\d]\S* +)*)(\d+)\b", re.IGNORECASE
)
SAYING = ("command", "prompt", "description", "file_path", "notebook_path", "content",
          "new_string", "new_source")
STATE = "push_state.md"
FILING = re.compile(r"\bgh +issue +(?:create|edit)\b")
WORK = {"declaration", "edit", "commit"}
DECLARE = f"{citations.LRM_SCRIPT} work --for <name> <clause> ..."
HOW = {
    "declaration": f"declare it with {DECLARE}",
    "edit": f"declare what it is for with {DECLARE}",
    "commit": "name it in the message",
    "agent": "name it in the prompt",
}
PUSH = (
    "All of that is committed, so push it now, its commits first when others stand before them,"
    " whether or not a run is going. Until then nothing else of deltahdl is read, changed or handed"
    " to an agent. When the push is refused, mend what refuses it or tell the user; when a fix"
    " needs more work, take its commit back with git reset --soft."
)
WAITS = "This {kind} is work on deltahdl, so it waits until that is finished, committed and pushed."
NAMES = (
    "This {kind} names none of them, so it waits. When it is for one of them, {how}, written as it"
    " stands here."
)
READ = "Read deltahdl now for that alone."
OUTSIDE = "Work outside src/, lib/cpp/ and test/src/ comes first, and this is open: {shown}."
HOOKS = (
    f"The open issues labelled '{started_issues.HOOKS_LABEL}' come before new work on deltahdl,"
    " whether or not they are started, and these are open: {shown}. One holds that work back until"
    f" it is closed or labelled '{rules.DECISION_LABEL}'. Only a change of deltahdl that is not"
    " pushed yet is finished before them."
)
STARTED = (
    "What is started is finished before anything new, and these issues, which pushed commits name,"
    " are still open: {shown}. python3 .claude/hooks/started_issues.py lists every one, the longest"
    " waiting first. One holds back all new work until it is closed or labelled 'needs decision': a"
    " fix that waits for its run finishes nothing. When another open issue has to be solved first,"
    " link that one on GitHub as blocking it, and work that one."
)
COVERAGE = (
    f"The open issues labelled '{UNIT}' come before those without a label and before any other"
    " task, and these are open: {shown}."
)
UNLABELLED = (
    "The open issues without a label come before any other task, and these are open: {shown}."
)
STRAYS = (
    "This commit names {strays}, which is neither started nor linked as blocking a started issue,"
    " so it waits."
)

ELSEWHERE = (
    "This is work for {names}, and task #{number}, the one in progress, names it neither in its"
    " subject nor in its description ({subject}). When it belongs to that task, write it in there"
    " with TaskUpdate; when it is other work, create a task for it that blocks #{number}, set"
    " #{number} back to pending and start the new one."
)
START = (
    "{first} Task #{number} ({subject}) is for none of that, so it does not start. Start the task"
    " that is: its title names the issue, or its title or description the failure. When there is"
    " none yet, create it and put it in front of the others with addBlocks."
)
OTHER = (
    "This names {named}, which is for task #{other} ({about}), and task #{number} ({subject}) is"
    " the one in progress. Nothing else is worked on, not even while a build or a run of it goes,"
    " so leave the work on it for its turn. A finding for its issue does not wait and is not kept"
    " as a note: put it in there now, in one command that ends in gh issue edit, which goes"
    " through. While there is nothing else to do for #{number}, end the turn."
    " When this belongs to #{number}, write it in there with TaskUpdate; when it has to come first,"
    " delete #{other}, create it again so that it blocks #{number}, set #{number} back to pending"
    " and start the new one."
)
REDECLARE = (
    "What is declared belongs to another task than #{number}, the one in progress, so declare this"
    f" change again with {DECLARE}."
)


@dataclasses.dataclass(frozen=True)
class Call:
    kind: str
    said: str = ""
    places: frozenset[str] = frozenset()

    def settled(self) -> bool:
        return self.kind == "read" or self.kind == "edit" and bool(self.said)


@dataclasses.dataclass(frozen=True)
class Level:
    rank: int
    first: str
    names: tuple[str, ...] = ()
    ready: bool = False

    def served(self, said: str) -> bool:
        return any(red_runs.named(said, name) for name in self.names)

    def strays(self, call: Call) -> list[str]:
        if self.rank != 3 or call.kind != "commit":
            return []
        named = dict.fromkeys(started_issues.REFS.findall(call.said))
        return [f"#{number}" for number in named if number not in self.names]


def found(root: Path, skipped: frozenset[str]) -> Iterator[tuple[str, str, str]]:
    path = red_runs.record_path(root)
    stops = [
        told
        for told in red_runs.failures(path, skipped)
        if told["name"] != UNIT and not told["said"].startswith(f"{UNIT}: ")
    ]
    if stops:
        record = json.loads(path.read_text())
        of = {failure["name"]: failure["workflow"] for failure in record["failures"]}
        for told in stops:
            workflow = of.get(told["name"], DELTAHDL)
            yield workflow, red_runs.shown_by(told, record["sha"]), told["name"]
    if red_runs.running(root):
        yield from red_runs.noted(path)


def unmended(root: Path, skipped: frozenset[str]) -> tuple[list[str], list[str]]:
    sent: dict[str, str] = {}
    outside: list[str] = []
    inside: list[str] = []
    for workflow, sha, name in found(root, skipped):
        if sha not in sent:
            sent[sha] = rules.git(root, "log", "--format=%B", f"{sha}..origin/{red_runs.MAIN}")
        left = inside if workflow == DELTAHDL else outside
        if name not in left and not red_runs.named(sent[sha], name):
            left.append(name)
    return outside, inside


def may_wait(message: str, names: Iterable[str], broken: Iterable[str]) -> bool:
    mends = any(red_runs.named(message, name) for name in broken)
    return not mends and any(name.startswith(WORKFLOWS) for name in names)


def outside_commits(root: Path, broken: list[str]) -> list[str]:
    return [
        commit
        for commit, message, names in red_runs.commits(root, UNSENT)
        if names
        and not any(name.startswith(citations.CHANGE_SCOPE) for name in names)
        and not may_wait(message, names, broken)
    ]


def outside_level(root: Path, broken: list[str], waiting: str) -> Level | None:
    changed = sorted(
        path
        for path in commit_files.status_paths(root, ".")
        if not path.startswith(citations.CHANGE_SCOPE)
    )
    left = [name for name in broken if not red_runs.named(waiting, name)] + changed
    waits = left or outside_commits(root, broken)
    if not waits:
        return None
    shown = red_runs.told_short(waits)
    return Level(1, OUTSIDE.format(shown=shown), ready=not left)


def under_way(root: Path) -> bool:
    changed = [commit_files.status_paths(root, ".")]
    changed += [set(names) for _, _, names in red_runs.commits(root, UNSENT)]
    return any(name.startswith(citations.CHANGE_SCOPE) for names in changed for name in names)


def open_hooks(root: Path, skipped: frozenset[str]) -> list[str]:
    return [] if under_way(root) else started_issues.about_hooks(root, skipped)


def told_first(said: str, waits: Iterable[str]) -> str:
    return said.format(shown=red_runs.told_short([f"#{number}" for number in waits]))


def hooks_level(root: Path, skipped: frozenset[str]) -> Level | None:
    waits = open_hooks(root, skipped)
    return Level(1, told_first(HOOKS, waits)) if waits else None


def failure_level(broken: list[str], waiting: str) -> Level | None:
    if not broken:
        return None
    written = all(red_runs.named(waiting, name) for name in broken)
    shown = red_runs.told_short(broken)
    first = f"What fails in deltahdl.yml comes before tasks and autopilot, and this fails: {shown}."
    return Level(2, first, tuple(broken), written)


def task_level(data: rules.Event, known: tuple[str, ...]) -> Level | None:
    tasks = {
        number: guard_task.ISSUE.findall(task.subject)
        for number, task in guard_task.open_tasks(data).items()
    }
    if not tasks:
        return None
    shown = red_runs.told_short([
        f"task {number}" + "".join(f" #{issue}" for issue in issues)
        for number, issues in tasks.items()
    ])
    issues = [issue for named in tasks.values() for issue in named]
    first = f"The tasks in the task list come before autopilot, and these are open: {shown}."
    return Level(4, first, (*known, *issues, *(f"task {number}" for number in tasks)))


def asked_for(data: rules.Event) -> list[str]:
    state = autopilot.load(rules.scratch_dir(data))
    group = state["group"][:1] if state is not None and state["form"] == "byissue" else []
    return [str(number) for number in group]


def later_level(data: rules.Event, root: Path) -> Level | None:
    begun = started_issues.started(root, autopilot.skipped_in(data))
    known = (*begun.names, *asked_for(data))
    if not begun.left:
        return task_level(data, known)
    return Level(3, told_first(STARTED, begun.left), known)


def top(data: rules.Event, root: Path, asked: Iterable[Call]) -> Level | None:
    skipped, settled = autopilot.skipped_in(data), all(call.settled() for call in asked)
    outside, inside = unmended(root, skipped)
    waiting = rules.git(root, "log", "--format=%B", UNSENT)
    level = outside_level(root, outside, waiting)
    if level is None and not settled:
        level = hooks_level(root, skipped)
    level = level or failure_level(inside, waiting)
    if level is not None or settled:
        return level
    return later_level(data, root)


def purpose(data: rules.Event) -> Path | None:
    stamps = rules.stamp_dir(data)
    return stamps / PURPOSE if stamps else None


def declared_for(data: rules.Event) -> str:
    path = purpose(data)
    return path.read_text() if path is not None and path.is_file() else ""


def keep_purpose(data: rules.Event, number: int, asked: Iterable[Call]) -> None:
    path = purpose(data)
    for call in asked:
        if call.kind == "declaration" and path is not None:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"{call.said}\ntask {number}")


def place_of(data: rules.Event, root: Path) -> str:
    tool_input = data["tool_input"]
    path = Path(tool_input.get("file_path") or tool_input["notebook_path"]).resolve()
    return rules.place_in(root, path, citations.PLACES) or ""


def file_call(data: rules.Event, root: Path) -> Iterator[Call]:
    place = place_of(data, root)
    if place.startswith(citations.CHANGE_SCOPE):
        if data["tool_name"] == "Read":
            yield Call("read", places=frozenset([place]))
        else:
            yield Call("edit", declared_for(data))


def shell_calls(data: rules.Event, root: Path) -> Iterator[Call]:
    command = data["tool_input"]["command"]
    visible = guard_bash.outside_heredocs(command)
    called = {match[1] for match in LRM.finditer(visible)}
    if "work" in called:
        yield Call("declaration", visible)
    if guard_bash.called(data, "commit"):
        commit = guard_bash.read_commit(data, command, root)
        if guard_bash.touches_scope(commit_files.entries(root, commit)):
            yield Call("commit", "\n\n".join(commit.messages))
    places = SCOPE.findall(visible.replace(f"{root}/", ""))
    if places or called - {"work"}:
        yield Call("read", places=frozenset([*places, *(called - {"work"})]))


def calls(data: rules.Event, root: Path) -> list[Call]:
    if data["tool_name"] == "Agent":
        prompt = data["tool_input"]["prompt"]
        about = SCOPE.search(prompt.replace(f"{root}/", "")) or LRM.search(prompt)
        return [Call("agent", prompt)] if about else []
    return list((shell_calls if data["tool_name"] == "Bash" else file_call)(data, root))


def changes_anything(data: rules.Event, root: Path) -> bool:
    if data["tool_name"] == "Bash":
        return bool(guard_bash.called(data, "commit"))
    return data["tool_name"] not in ("Agent", "Read") and bool(place_of(data, root))


def off_the_task(
    data: rules.Event, tasks: guard_task.Tasks, level: Level | None, asked: Iterable[Call]
) -> str | None:
    number = guard_task.first(tasks)
    task, declared = tasks[number], declared_for(data)
    open_work = level.names if level else ()
    for call in asked:
        if call.kind == "declaration":
            names = [name for name in open_work if red_runs.named(call.said, name)]
            if names and not any(red_runs.named(task.text, name) for name in names):
                shown = red_runs.told_short(names)
                return ELSEWHERE.format(names=shown, number=number, subject=task.subject)
        elif call.kind in WORK and declared and not red_runs.named(declared, f"task {number}"):
            return REDECLARE.format(number=number)
    return None


def held_back(
    data: rules.Event, tasks: guard_task.Tasks, level: Level | None, asked: Iterable[Call]
) -> str | None:
    return guard_task.held_back(tasks) or off_the_task(data, tasks, level, asked)


def has_rules_of_its_own(data: rules.Event, root: Path, said: str) -> bool:
    if STATE in said or ci_wait.recorded(root, str(data.get("session_id"))) is not None:
        return True
    return data["tool_name"] == "Bash" and bool(
        FILING.search(said) or guard_bash.called(data, "commit") or guard_bash.called(data, "push")
    )


def names_another(tasks: guard_task.Tasks, begun: int, said: str) -> tuple[int, str] | None:
    known = set(NUMBER.findall(tasks[begun].text))
    named = set(TASK.findall(said)) - known
    issues = {*guard_task.ISSUE.findall(said), *ISSUE.findall(said)} - known
    for number, task in tasks.items():
        if str(number) in named:
            return number, f"task {number}"
        for issue in guard_task.ISSUE.findall(task.subject):
            if issue in issues:
                return number, f"#{issue}"
    return None


def another_task(data: rules.Event, root: Path, tasks: guard_task.Tasks) -> str | None:
    begun = next((number for number, task in tasks.items() if task.begun), None)
    if begun is None or data["tool_name"] == "Read":
        return None
    said = "\n".join(str(data["tool_input"].get(key, "")) for key in SAYING)
    elsewhere = names_another(tasks, begun, said)
    if elsewhere is None or has_rules_of_its_own(data, root, said):
        return None
    other, named = elsewhere
    return OTHER.format(
        named=named, other=other, about=tasks[other].subject, number=begun,
        subject=tasks[begun].subject,
    )


def refusal(root: Path, level: Level, call: Call) -> str | None:
    if call.kind == "read":
        strays = level.ready and call.places - red_runs.fixed_files(root, level.names)
        return f"{level.first} {PUSH}" if strays else None
    unstarted = level.strays(call)
    if level.served(call.said) and not unstarted:
        return None
    if level.ready:
        return f"{level.first} {PUSH}"
    if unstarted:
        return f"{level.first} {STRAYS.format(strays=', '.join(unstarted))}"
    told = WAITS if level.rank == 1 else NAMES
    return f"{level.first} {told.format(kind=call.kind, how=HOW[call.kind])}"


def issues_first(
    data: rules.Event, root: Path, skipped: frozenset[str]
) -> Iterator[tuple[str, Iterable[str]]]:
    begun, asked = started_issues.started(root, skipped), asked_for(data)
    if begun.left:
        yield told_first(STARTED, begun.left), [*begun.names, *asked]
    if under_way(root):
        return
    gaps = started_issues.labelled(root, UNIT, skipped)
    if gaps:
        yield told_first(COVERAGE, gaps), [*gaps, *asked]
    bare = started_issues.unlabelled(root, skipped)
    if bare:
        yield told_first(UNLABELLED, bare), [*bare, *asked]


def coming_first(
    data: rules.Event, root: Path, task: guard_task.Task
) -> Iterator[tuple[str, Iterable[str], str]]:
    skipped = autopilot.skipped_in(data)
    issues = " ".join(f"#{number}" for number in guard_task.ISSUE.findall(task.subject))
    outside, inside = unmended(root, skipped)
    if outside:
        yield OUTSIDE.format(shown=red_runs.told_short(outside)), outside, task.text
    waits = open_hooks(root, skipped)
    if waits:
        yield told_first(HOOKS, waits), waits, issues
    fails = failure_level(inside, "")
    if fails:
        yield fails.first, fails.names, task.text
    for first, names in issues_first(data, root, skipped):
        yield first, names, issues


def refused_start(data: rules.Event, root: Path) -> str | None:
    given = data["tool_input"]
    number = given["taskId"]
    held = guard_task.read(guard_task.tasks_folder(data) / f"{number}.json")
    if held is None or not (given.get("status") or given.get("subject")):
        return None
    changed = {key: given[key] for key in ("subject", "description", "status") if given.get(key)}
    after = {**held, **changed}
    if after["status"] != guard_task.BEGUN:
        return None
    task = guard_task.made(int(number), after, ())
    first, names, said = next(coming_first(data, root, task), ("", (), ""))
    if not first or any(red_runs.named(said, name) for name in names):
        return None
    return START.format(first=first, number=number, subject=task.subject)


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    root = rules.project_dir(data).resolve()
    try:
        if data["tool_name"] == "TaskUpdate":
            told = refused_start(data, root)
            if told is not None:
                rules.deny([told], [])
            return
        asked = calls(data, root)
        level = top(data, root, asked) if asked else None
    except (commit_files.Unread, started_issues.Unanswered) as error:
        rules.deny([str(error)], [])
        return
    refused = [refusal(root, level, call) for call in asked] if level else []
    if any(refused):
        rules.deny(dict.fromkeys(filter(None, refused)), [])
        return
    tasks = guard_task.open_tasks(data)
    changes = changes_anything(data, root) or any(call.kind in WORK for call in asked)
    told = held_back(data, tasks, level, asked) if changes else None
    told = told or another_task(data, root, tasks)
    if told is not None:
        rules.deny([told], [])
        return
    if changes:
        keep_purpose(data, guard_task.first(tasks), asked)
    if level and level.rank < 3 and any(call.kind == "read" for call in asked):
        unseen = rules.once(data, [f"{level.first} {READ}"])
        if unseen:
            rules.emit_context("PreToolUse", unseen)


if __name__ == "__main__":
    main()
