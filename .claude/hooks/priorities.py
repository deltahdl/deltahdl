import dataclasses
import json
import re
from collections.abc import Iterable, Iterator
from pathlib import Path

import autopilot
import citations
import guard_bash
import push_runs
import red_runs
import rules
import started_issues

TASKS = Path.home() / ".claude/tasks"
DELTAHDL = "deltahdl"
UNIT = red_runs.EXCEPTED[0]
UNSENT = f"origin/{red_runs.MAIN}..HEAD"
SCOPE = re.compile(
    r"(?<![\w./*-])(?:\./)?((?:src|test/src|lib/cpp)(?:/[^\s\"'`;&|<>(){}:,]*)?)(?![\w.-])"
)
LRM = re.compile(r"\blrm\.py(?:\s+--doc[ =]\S+)?\s+(show|search|related|work)\b")
ISSUE = re.compile(r"#(\d+)\b")
PURPOSE = "work_for"
DECLARE = f"{citations.LRM_SCRIPT} work --for <name> <clause> ..."
HOW = {
    "declaration": f"declare it with {DECLARE}",
    "edit": f"declare what it is for with {DECLARE}",
    "commit": "name it in the message",
    "agent": "name it in the prompt",
}
PUSH = (
    "All of that is committed and can go out, so push it now, its commits first when others stand"
    " before them. Until then nothing else of deltahdl is read, changed or handed to an agent. When"
    " the push is refused, mend what refuses it or tell the user; when a fix needs more work, take"
    " its commit back with git reset --soft."
)
WAITS = "This {kind} is work on deltahdl, so it waits until that is finished, committed and pushed."
NAMES = (
    "This {kind} names none of them, so it waits. When it is for one of them, {how}, written as it"
    " stands here."
)
READ = "Read deltahdl now for that alone."
STARTED = (
    "What is started is finished before anything new, and these open issues, which commits that a"
    " passing run has judged name, are not finished: {shown}. python3"
    " .claude/hooks/started_issues.py lists every one, the longest waiting first. One stops holding"
    " new work once it is closed, once a further commit naming it waits for its run, or once it is"
    " labelled 'needs decision'. When another open issue has to be solved first, link that one on"
    " GitHub as blocking it, and work that one."
)
STRAYS = (
    "This commit names {strays}, which is neither started nor linked as blocking a started issue,"
    " so it waits."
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
        told["name"]
        for told in red_runs.failures(path, skipped)
        if told["name"] != UNIT and not told["said"].startswith(f"{UNIT}: ")
    ]
    if stops:
        record = json.loads(path.read_text())
        of = {failure["name"]: failure["workflow"] for failure in record["failures"]}
        for name in stops:
            yield of.get(name, DELTAHDL), record["sha"], name
    if red_runs.running(root):
        for note in sorted(path.with_name(red_runs.WATCHED).glob(f"*{red_runs.NOTE}")):
            held = json.loads(note.read_text())
            for name in held["names"]:
                yield note.name.partition(".")[0], held["sha"], name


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


def outside_commits(root: Path) -> dict[str, list[str]]:
    log = rules.git(root, "log", "--format=%x1e%h", "--name-only", "--no-renames", UNSENT)
    commits = {
        commit: list(filter(None, names))
        for commit, *names in (entry.splitlines() for entry in log.split("\x1e")[1:])
    }
    return {
        commit: names
        for commit, names in commits.items()
        if names and not any(name.startswith(citations.CHANGE_SCOPE) for name in names)
    }


def would_wait(root: Path, names: Iterable[str]) -> bool:
    titles = push_runs.started_by(root, "HEAD", names)
    return bool(titles) and bool(push_runs.cancelled(push_runs.latest(root), titles))


def outside_level(root: Path, broken: list[str], waiting: str) -> Level | None:
    changed = sorted(
        path
        for path in guard_bash.status_paths(root, ".")
        if not path.startswith(citations.CHANGE_SCOPE)
    )
    left = [name for name in broken if not red_runs.named(waiting, name)] + changed
    commits = {} if left else outside_commits(root)
    if commits and would_wait(root, [name for names in commits.values() for name in names]):
        commits = {}
    if not left and not commits:
        return None
    shown = red_runs.told_short(left or list(commits))
    first = f"Work outside src/, lib/cpp/ and test/src/ comes first, and this is open: {shown}."
    return Level(1, first, ready=not left)


def failure_level(root: Path, broken: list[str], waiting: str) -> Level | None:
    written = all(red_runs.named(waiting, name) for name in broken)
    if not broken or written and red_runs.running(root):
        return None
    shown = red_runs.told_short(broken)
    first = f"What fails in deltahdl.yml comes before tasks and autopilot, and this fails: {shown}."
    return Level(2, first, tuple(broken), written)


def task_level(data: rules.Event, known: tuple[str, ...]) -> Level | None:
    held = [
        json.loads(path.read_text())
        for path in (TASKS / str(data.get("session_id"))).glob("*.json")
    ]
    tasks = {
        int(task["id"]): ISSUE.findall(task["subject"])
        for task in held
        if task["status"] != "completed"
    }
    if not tasks:
        return None
    shown = red_runs.told_short([
        f"task {number}" + "".join(f" #{issue}" for issue in tasks[number])
        for number in sorted(tasks)
    ])
    issues = [issue for named in tasks.values() for issue in named]
    first = f"The tasks in the task list come before autopilot, and these are open: {shown}."
    return Level(4, first, (*known, *issues, *(f"task {number}" for number in tasks)))


def later_level(data: rules.Event, root: Path) -> Level | None:
    begun = started_issues.started(root, autopilot.skipped_in(data))
    state = autopilot.load(rules.scratch_dir(data))
    asked = state["group"][:1] if state is not None and state["form"] == "byissue" else []
    known = (*begun.names, *map(str, asked))
    if not begun.left:
        return task_level(data, known)
    shown = red_runs.told_short([f"#{number}" for number in begun.left])
    return Level(3, STARTED.format(shown=shown), known)


def top(data: rules.Event, root: Path, asked: Iterable[Call]) -> Level | None:
    outside, inside = unmended(root, autopilot.skipped_in(data))
    waiting = rules.git(root, "log", "--format=%B", UNSENT)
    level = outside_level(root, outside, waiting) or failure_level(root, inside, waiting)
    if level is not None or all(call.settled() for call in asked):
        return level
    return later_level(data, root)


def purpose(data: rules.Event) -> Path | None:
    stamps = rules.stamp_dir(data)
    return stamps / PURPOSE if stamps else None


def declared_for(data: rules.Event) -> str:
    path = purpose(data)
    return path.read_text() if path is not None and path.is_file() else ""


def file_call(data: rules.Event, root: Path) -> Iterator[Call]:
    tool_input = data["tool_input"]
    path = Path(tool_input.get("file_path") or tool_input["notebook_path"]).resolve()
    place = path.relative_to(root).as_posix() if path.is_relative_to(root) else ""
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
    if guard_bash.COMMIT.search(visible) and guard_bash.touches_scope(
        guard_bash.commit_entries(visible, root)
    ):
        yield Call("commit", guard_bash.commit_message(command, visible, root) or "")
    places = SCOPE.findall(visible.replace(f"{root}/", ""))
    if places or called - {"work"}:
        yield Call("read", places=frozenset([*places, *(called - {"work"})]))


def calls(data: rules.Event, root: Path) -> list[Call]:
    if data["tool_name"] == "Agent":
        prompt = data["tool_input"]["prompt"]
        about = SCOPE.search(prompt.replace(f"{root}/", "")) or LRM.search(prompt)
        return [Call("agent", prompt)] if about else []
    return list((shell_calls if data["tool_name"] == "Bash" else file_call)(data, root))


def refusal(root: Path, level: Level, call: Call) -> str | None:
    if call.kind == "read":
        strays = level.ready and call.places - red_runs.fixed_files(root, level.names)
        return f"{level.first} {PUSH}" if strays else None
    strays = level.strays(call)
    if level.served(call.said) and not strays:
        return None
    if level.ready:
        return f"{level.first} {PUSH}"
    if strays:
        return f"{level.first} {STRAYS.format(strays=', '.join(strays))}"
    told = WAITS if level.rank == 1 else NAMES
    return f"{level.first} {told.format(kind=call.kind, how=HOW[call.kind])}"


def main() -> None:
    data = rules.read_input()
    if rules.from_agent(data):
        return
    root = rules.project_dir(data).resolve()
    asked = calls(data, root)
    try:
        level = top(data, root, asked) if asked else None
    except started_issues.Unanswered as error:
        rules.deny([str(error)], [])
        return
    refused = [refusal(root, level, call) for call in asked] if level else []
    if any(refused):
        rules.deny(dict.fromkeys(filter(None, refused)), [])
        return
    path = purpose(data)
    for call in asked:
        if call.kind == "declaration" and path is not None:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(call.said)
    if level and level.rank < 3 and any(call.kind == "read" for call in asked):
        rules.emit_context("PreToolUse", [f"{level.first} {READ}"])


if __name__ == "__main__":
    main()
