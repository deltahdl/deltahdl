import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections.abc import Container, Iterable
from pathlib import Path
from typing import Any

Event = dict[str, Any]

DECISION_LABEL = "needs decision"
RESEARCH_HEADING = "## What each related clause gives"
WAITING_HEADING = "## Failures that wait on it"
GAP_AIM = 1000
TEXT_LIMIT = 10000
CUT = "\n[Cut here: Claude Code shows less than 10000 characters of what a hook says.]"
PUSH_STATE = "push_state.md"
UNFILED = re.compile(
    r"(?<![\w\"'“‘])(?:(?<!\bha[sd] )(?<!\bhave )to (?:file|be (?:filed|added|checked))"
    r"|still to (?:add|check)|to add to|filed yet|yet filed|no issue yet)\b",
    re.IGNORECASE,
)
FILE_NOW = (
    "{where} says that something is still to be filed, added or checked. A finding goes into an"
    " issue as soon as it is made, so before any other work put each one below that has none into"
    " an issue, with gh issue edit when an open one holds its problem and gh issue create"
    " otherwise, and take the note out or write the issue's number in its place. While a run of"
    " deltahdl.yml goes on this waits for its end. A line below that is about no finding needs no"
    " issue, only other words."
)
MERGE = (
    "merge-tree",
    "--write-tree",
    "--allow-unrelated-histories",
    "--name-only",
    "--no-messages",
    "-z",
)

PRIORITY_RULES = """\
Work has a fixed order, and .claude/hooks/priorities.py refuses work on deltahdl, anything under \
src/, lib/cpp/ or test/src/, while something before it is open: first any work outside those \
folders, which is open while a file there is changed and not committed, a commit of it is not \
pushed, or a workflow other than deltahdl.yml fails, though a commit that changes anything under \
.github/ and mends no such failure holds nothing back and goes out with the push of other work. \
Second come the open issues labelled hooks, whether or not they are begun, unless one is also \
labelled 'needs decision' or another open issue blocks it, and only a change of deltahdl that is \
not pushed yet is finished before them; third what fails in deltahdl.yml, the gaps of \
assert-coverage-unit-tests alone left out; fourth what is started, every open issue that a commit \
names, until it is closed; fifth the open issues labelled assert-coverage-unit-tests; sixth the \
open issues without a label; then the other tasks in the task list; and last autopilot. In the \
fifth and sixth an issue that waits for a person's decision holds nothing up, and one that another \
open issue blocks has that one worked in its place. A fix \
that waits for its run finishes nothing, so once a push is out nothing new is begun until a run \
shows every issue it names solved and each is closed. A change to deltahdl is declared with \
python3 .claude/scripts/lrm.py work --for <name> <clause> ..., and its commit names the same: the \
failure as the verdict writes it, an issue that is started, or once none of those is left one \
that an open task names in its title. An agent's prompt about deltahdl names it too. Once every \
open fix of a level is committed, nothing else of deltahdl is even read until it is pushed. A \
finding about deltahdl is filed as an issue at once and waits behind what is started; one that a \
started issue cannot be finished without is linked on GitHub as blocking it, and is then worked \
first. A problem of a hook is filed only when it came up in real work and is likely to matter \
again, or when the user asks for it, and gaps in the hooks are not looked for.
The task list shows that order, and .claude/hooks/guard_task.py and priorities.py keep it to one \
task at a time: every open task but the first is blocked by the one before it, a new one takes its \
place in the line as soon as it is created, and only the first can be in progress. priorities.py \
checks that order again whenever a task is started, and refuses one that is not for the highest \
level with open work. Nothing in the repository is edited, declared or committed unless the first \
task is in progress, and a change to deltahdl only when that task names what it is declared for. \
So whatever is begun gets its task first, an issue already started included, ahead of the others \
when it comes before them. A task is completed, and then deleted, only once every issue its title \
names is closed: the task of a fix stays in the list after the push, until a run has shown the fix \
and the issue is closed. \
.claude/hooks/guard_task.py refuses it before that, and refuses to delete the only open task that \
names an open issue a commit already names. When that run shows a failure that comes first, the \
task goes back to pending and the one of the failure is put in front of it."""

COMMIT_RULES = """\
For every commit and push:
- Read every function the change writes or grows against etc/clang_tidy/src.yml: at most 50 \
statements, 4 levels of nesting, 5 parameters, 200 lines and a cognitive complexity of 15.
- Read it for these clang-tidy checks as well: performance-unnecessary-value-param \
(take a std::function or other heavy object by const reference), \
performance-inefficient-vector-operation (reserve before a push_back loop), \
performance-inefficient-string-concatenation (build a string once, not with repeated + in a loop), \
bugprone-unchecked-optional-access (test an optional before reading it) and misc-include-cleaner \
(include what is used and nothing more).
- Every brace initializer names every field; when a struct gains a field, every initializer of it \
gains it too (-Wmissing-field-initializers is an error).
- Read each new test's SystemVerilog as a design IEEE 1800-2023 judges: it must be legal where the \
test expects acceptance (a variable declared with an initializer in a static block, for one, needs \
static or automatic).
- Every case the push fixes has its test, each forbidden form reported beside its nearest allowed \
form accepted without a report.
- A test deleted or weakened: the commit says what it asserted, what the standard requires and \
which remaining test shows each of its correct cases.
- Every branch the change adds has a test that takes it, and a guard is removed only after every \
caller of it has been read.
- Nothing in the change hides a failure, wherever it sits in the repository: a failure ends in a \
raise, a non-zero exit or a report that reaches whoever must act, after at most a bounded retry \
with backoff; never a swallowed error, a fallback value, a skipped item, or a detour to another \
command that depends on the same broken thing.
- Each issue's work in commits of its own naming it with Refs #N, a finding's fix included, which \
names the issue filed for it and says what deltahdl did, what the clause requires and what it \
does now. One push finishes one task, which holds one issue, a batch of coverage gaps excepted: \
.claude/hooks/whole_task.py refuses a push that changes deltahdl while the issue of the task in \
progress has no commit in it or an unticked case that names no test of the pushed tree, while an \
open issue blocks that one, while work of the task is left out of it, and while it holds work of \
another. .claude/hooks/push_runs.py refuses one that would start \
deltahdl.yml while a run of deltahdl.yml is going; any other cancels the unfinished run of each \
workflow it starts. A commit that fixes a failure of the last verdict names it as the verdict \
writes it, and one that does a task names the task's issue.
- Read the whole change before it goes, and trace each new test through the code it reaches to \
the outcome the standard requires. Before a change to deltahdl is committed, build and run the \
test targets it touches: python3 .claude/scripts/local_build.py sync, with a --file <path>=<path> \
for each file changed, lays it over HEAD, then local_build.py test <target> ... builds and runs \
the targets it names, as many as the change needs, in the background. The commit says which were \
run. Any other local build is refused, and so are clang-tidy, the assert-cpp-* programs and \
assert_tests_are_in_their_tier: CI builds, tests and checks the rest, and its run of the push \
gives the verdict.
- After the push, .claude/hooks/watch_push.py watches it by itself, so start no watch by hand: one \
watch for each workflow wakes you as soon as a job of its run fails, that of deltahdl.yml once its \
run has ended, and one runs .claude/scripts/judge_run.py and wakes you with the verdict on all the \
runs. When a later push cancels them, both go on to that push, whose runs hold these commits too.
- While a run of deltahdl.yml goes on nothing is done at all, and .claude/hooks/ci_wait.py refuses \
every call but those of a turn that a message of the user's starts. So before a push that starts \
it, let every background command end and bring push_state.md and the task list up to date, and end \
the turn as soon as the push is out."""

CHANGE_RULES = """\
For a change to deltahdl's source or its tests:
- ~/IEEE 1800-2023.pdf is the source of truth for SystemVerilog and ~/IEEE 1800.2-2020.pdf for \
UVM; cite clauses and never quote their text.
- sv-tests carries IEEE 1800-2017 clause numbers: resolve each to its 2023 clause, and let no 2017 \
number, wording or rule reach deltahdl.
- A refactor or lint fix rests on the clauses of the code it touches and keeps their behavior.
- The cases an issue lists when its work starts are all it will hold. Read them first: when they \
need more than one fix, split the issue so that each part has one. Write the fix for the rule and \
not for the example, but once the first change is made add no case to the list: another form of \
the rule that turns out wrong or untested, in another place, with another type or written another \
way, is filed as an issue of its own, the forms one fix would correct together in one. A form that \
was right before the fix and is wrong after it is the one exception: the same issue mends it.
- Every section of IEEE 1800-2023 has been swept and each case already has a test under test/: a \
plain name passes, and DISABLED_ marks what deltahdl does not yet do. Start from that test.
- Before adding a test, search all of test/ for one that shows the case, open it, trace the code \
it runs, and add yours only once you can name what it catches that the existing one does not.
- Put the test in the lowest tier that can show it: a unit test unless it needs a real file, \
program, shared library or network connection (integration), and an end-to-end test only for a run \
of the deltahdl program from its command line.
- Write each case's test before its fix and see it fail with the test alone laid over HEAD: for \
the reason its issue names, or it has found another defect, which is filed as an issue when no \
open one lists it and waits its turn.
- A design tried by hand in the scratchpad becomes a test in the same task, a DISABLED_ one where \
deltahdl gets it wrong, once its outcome was read out of the standard twice, by you before you \
look at deltahdl's output and by an lrm-reader agent that sees neither, with the same result. \
Where the standard leaves it open there is no test: a question for a person is filed. \
.claude/hooks/design_tests.py refuses the push until then and says how each design records it.
- No comments; a file holds at most 1000 lines, and a split family of test files takes letter \
suffixes."""

ISSUE_RULES = f"""\
For this issue:
- One issue holds one problem: one thing deltahdl gets wrong or leaves untested that one fix \
corrects, and lists the cases known to need it. Keep it small enough to finish in one push. Split \
an issue found holding two problems before its work starts, or as soon as it shows: this one keeps \
the first and a new issue takes the other. Merge one that repeats another open issue.
- Every problem of deltahdl met that no open issue lists is filed as an issue at once, whenever \
and however it is found, a failure the verdict lists included. A lint error alone is never filed, \
whichever linter reports it: it is fixed in a commit that names the job that failed, with no Refs \
line. \
Search the open issues first: a new case of a problem one of them holds is added to that issue \
instead, unless work on it has started, when the case gets an issue of its own. Its fix, with its \
tests, waits until what is started is finished, unless a started issue cannot be finished without \
it: then link it on GitHub as blocking that issue, put the unfinished work aside, and give it a \
task in front and a push of its own. \
One with the hooks label waits only for a change of deltahdl not pushed yet, and gets its task \
ahead of the others. One that needs a person's decision is labelled 'needs decision' with every \
other label it needs, and gets no fix until decided. Filing waits for no verdict, whatever the \
last one lists, and only for a run of deltahdl.yml to end, since nothing is done while one goes \
on.
- A problem of a hook or script of .claude/ is filed only when it is worth fixing: it got in the \
way or missed something during real work, which the body shows, and that is likely to matter \
again, or the user asked for it. Do not look for gaps in the hooks, and do not try out ways past \
them. Tell the user of any other problem of a hook in a sentence, and go on with the work.
- A standard's issue carries the standard's label (IEEE 1800-2023, IEEE 1800.2-2020 or IEEE \
1735-2023) and its clause label (§N or Annex X, created first when the repository has none); an \
issue about deltahdl itself carries neither. An issue about .claude/memories/ carries the \
memories label and one about .claude/hooks/ or .claude/scripts/ the hooks label, and either \
carries 'needs decision' as well when its fix would loosen a gate or a hook or reverse a decision \
of the user's.
- Before working on an issue, check that its title, body and labels are up to date, and correct \
them.
- Label an issue 'needs decision' only after checking it against the rules and its links, and \
after researching the standard as python3 .claude/scripts/lrm.py related sets out: every clause it \
lists is shown whole and answered for in the body's section '## What each related clause gives', \
and the gh issue create or edit that puts the label on carries that body, or is refused. An issue \
met with the label already on is researched the same way unless its body has that section. When \
the research settles the question, write the answer in, take the label off and work the issue; \
when it truly needs a person, rewrite its title and body, label it, and move on to the next issue.
- A failure a verdict lists that only a person's decision can mend is listed in that issue's body, \
in a section '{WAITING_HEADING}', as a list item that begins with its name in backticks, written \
as the verdict writes it. A function's name covers every gap under it, so it goes there only once \
every other gap of the function is closed. An autopilot run that skips a label of the issue is \
then not held by it.
- Sections open with ## headings, the standard is cited and never quoted, and only jdrowne's \
comments count."""

LRM_RULES = """\
Claims about a standard:
- Before stating what IEEE 1800-2023 or IEEE 1800.2-2020 requires, allows or forbids, run python3 \
.claude/scripts/lrm.py show <clause> (add --doc 1800.2-2020 for UVM) and find the sentence or \
syntax rule that says it; cite that clause with a § of its own or as Annex X, a plain § meaning \
IEEE 1800-2023 and a UVM clause written 1800.2-2020 §N or UVM §N: the hooks do not read a number \
alone as a clause. A new Subclause("…") that cites a clause not shown whole since the last \
compaction is refused, and so is the message of a commit that changes src/, lib/cpp/ or test/src/ \
when it cites such a clause.
- deltahdl's diagnostics, comments, code and tests are what is judged; they are never the source \
of a rule.
- Every statement of what deltahdl, a test, a design or a CI run does, in an answer, a summary, an \
interim note, a commit or an issue, is a comparison written out in the same paragraph or item: \
deltahdl does Y (traced or run); the subclause, shown since the last compaction, requires X, \
paraphrased from its sentence; so deltahdl meets it or breaks it, or the case is untested. A \
clause number set beside a claim, as in '§26.3: the name binds to the import' or 'per §6.18', \
links nothing, and the message of a commit that changes deltahdl is refused when it opens a line \
with a clause as its label. No hook checks the rest of this form, so hold to it in every text.
- Open the clause before deciding: a fix, a test's expectation or a design's legality is settled \
only once the clause that governs it has been shown since the last compaction, never from memory \
with the clause looked up afterwards.
- Nothing is inferred: what is claimed rests on sentences read and cited. What two or more of them \
settle together is settled, and is no inference: where one clause says what a construct is and \
another what holds for such a thing, the case is answered though neither names it. Never write \
that the standard does not say after reading only the clause a question starts from. First run \
python3 .claude/scripts/lrm.py related <clause> ... --term <regex> --term <regex>, and show and \
weigh every clause it lists: parents, sisters, children, cousins, those named, those naming, and \
those elsewhere that hold all the terms. A point they leave open together is filed as an issue \
labelled 'needs decision' that answers for each; it gets no test and no fix until decided.
- deltahdl holds only code that directly supports a clause. Code no sentence backs, such as a \
report of a form no clause forbids, is never written. Code found unbacked, code that runs and does \
something no clause asks for, is filed as an issue labelled 'needs decision', naming the code, the \
tests that assert it and the clauses read; only a person decides whether it is removed. Dead code, \
which nothing in deltahdl reaches, is not unbacked code: its 'dead code' issues are fixed without \
asking."""

DECISION_RULES = f"""\
Whether a question needs a person's decision is settled by research, done before an issue is \
labelled '{DECISION_LABEL}' and again whenever one that has the label is met:
- Run python3 .claude/scripts/lrm.py related <clause> ... --term <regex> --term <regex>, with the \
clause of every construct the question touches and a term for each of the things whose meeting it \
asks about (and again with --doc 1800.2-2020 for a question about UVM). It lists the parent, \
child, sister and cousin clauses, those each names, those that name it, and every clause elsewhere \
that holds all the terms. Weigh by title the sisters it leaves out.
- Show every one whole with lrm.py show, and ask what it says about the question, alone and beside \
the others. What a construct is by one clause, and what another requires of such a thing, answer \
the case together though neither names it. When a clause brings in another construct or term, run \
related again with it added to the others.
- When they settle it, write the answer into the issue with the clauses it rests on, take the \
label off, and work the issue like any other.
- When they leave it open, rewrite the body with a section headed '{RESEARCH_HEADING}' that says \
what each clause gives the question, or that it gives nothing and why, and then why they leave it \
open together. Write that body to a file in a call of its own, and put the label on, though it be \
on already, in the gh issue create or edit that passes the file with --body-file: the hook refuses \
the label until every clause listed has been shown whole and is answered for there. A question no \
clause bears on, such as loosening a hook, carries a line 'No clause: <reason>' instead.
- A body with that section shows the research is done, and the issue is left to the person. While \
a job other than the unit and integration coverage gates fails, an issue met that names none of \
its failures is written in push_state.md and researched once that job passes."""

CONTINUE_START = "Carry on with the work in hand"

CONTINUE_RULES = f"""\
Autopilot is on, so check CronList for the continue reminder: one recurring CronCreate job every \
30 minutes (cron \
*/30 * * * *) whose prompt reads: {CONTINUE_START}: read {{scratch}}/push_state.md if \
it exists and the task list, continue whatever is unfinished, and if nothing is in hand stay idle \
and take on nothing new. Keep its first words as they stand here: by them \
.claude/hooks/ci_wait.py drops it while a run of deltahdl.yml is going. When CronList shows none, \
schedule it, during a run too: no hook refuses the calls that keep it. It carries no rules, and it \
lives only while autopilot is on."""

REMINDER_OFF_RULES = """\
Autopilot is off: call CronList and CronDelete every job it shows, the continue reminder included, \
and schedule no \
reminder until autopilot starts again."""

CLOSE_RULES = """\
Before closing this issue:
- .claude/scripts/judge_run.py has judged the runs of the push that finished it, or of a later \
one that cancelled them: every job but assert-coverage-unit-tests and \
assert-coverage-integration-tests passed, and neither of those two reports a gap the issue \
lists or one on a line the issue's own commits added.
- Every test the issue lists is in the tree at the pushed commit under its plain name, with no \
DISABLED_ prefix.
- Rewrite the body, ticking each case and saying what the fix did.
- Close it with gh issue close N --reason completed --comment naming each commit that fixed it and \
the run that showed it, then read the state back with gh issue view N --json state."""

RED_RULES = f"""\
The last run is not green: a job other than assert-coverage-unit-tests and \
assert-coverage-integration-tests fails. The failures of those jobs come first, and no batch of \
the gaps those two gates report begins until a run passes every other job. Until the fix of each \
is pushed, a commit that changes deltahdl and names none of these failures is refused, and so is \
a push that holds one. A finding met on the way is filed as an issue the moment it is found, \
unless it is a lint error, which gets no issue. \
A gap of assert-coverage-e2e-tests is one of these failures. \
One kind alone holds nothing: a failure an open issue lists under '{WAITING_HEADING}', while \
autopilot runs with --skip-label for a label that issue carries. Trace each failure to the code \
that causes it and fix it there, with the clauses, tests and issue its fix needs, never by \
weakening a test or a gate. Fix every one the push can take, name each in the commit that fixes \
it, and push with no batch of gaps beside them. When a hook refuses what the user asks for \
directly, tell them so."""

GAP_RULES = f"""\
The last run is green: every job passes but assert-coverage-unit-tests and \
assert-coverage-integration-tests. The gaps of the second come before the tasks in the task list, \
and those come before the gaps of the first, which autopilot works batch by batch. A finding is \
filed as an issue the moment it is found. What is started is finished first, so a \
batch takes the gaps of issues that commits already name before any other. The list holds every \
gap, whichever push left it. One kind alone holds nothing: a gap an open issue lists under \
'{WAITING_HEADING}', while autopilot runs with --skip-label for a label that issue carries. Trace \
each gap to its cause and close it there, with the clauses, tests and issue its fix needs, never \
by weakening a test or a gate, and name its function in the commit that closes it. Work towards \
{GAP_AIM} or more at a time, or all of them when fewer are listed. Any of them will do, wherever \
they stand in the list, so pick ones that go together, trace them together and send their fixes \
out in one push. The issues of a batch share source files, and a batch \
that is smaller for it has its reason. A push with fewer goes out when there is a reason for it, \
and the user is told it. What the user asks for directly comes first."""

CI_RULES = """\
A run of deltahdl.yml is going, and nothing at all is done until it has ended. End the turn now, \
with no further call: no reading, tracing, drafting, building, editing, filing, committing or \
pushing, no task or memory kept up, and no look at the run. The verdict of judge_run.py starts the \
work again. Only what a message of the user's asks for is done, in the turn that message starts, \
and that turn too ends with a push of its own that starts a run."""

CI_ASKED_RULES = """\
A run of deltahdl.yml is going, when nothing is done but what the user's own message asks for. Do \
exactly that and end the turn; the rest of the work waits until the run has ended. A push that \
would start deltahdl.yml again is refused before then, even one the user asks for: say so, and \
make it once the run has ended."""

CI_UNWATCHED_RULES = """\
The last push has no verdict yet and judge_run.py is not watching it now, as after a restart of \
the computer, so a run of deltahdl.yml may be going without the hooks knowing. The next Bash \
command starts the watch again. What the user's message asks for is done either way. Before \
anything beyond it, look with gh run list --workflow deltahdl.yml --limit 3, and when a run is \
going, end the turn once the user's request is done."""

WATCHED_RULES = """\
judge_run.py is watching the last push, and no run of deltahdl.yml is going. So nothing waits but \
the closing of issues: tracing and writing fixes, edits, scripts, commits, issues and the next \
push all go on, each under its own rules. A push made now makes GitHub cancel the unfinished run \
of each workflow it starts, and the new run, which holds the older commits too, is the one that \
verifies them. An issue is closed only once a run that holds its commits is judged. The \
notification of judge_run.py brings that, so never sleep or poll for it. A job other than \
assert-coverage-unit-tests and assert-coverage-integration-tests that fails is worked as soon as \
its watch tells of it, before the verdict: until its fix is pushed, a push with a commit that \
changes deltahdl and does not name it is refused."""


class GitFailed(RuntimeError):
    pass


def run_git(
    root: Path, args: Iterable[str], fine: Container[int]
) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=True,
        errors="replace",
        check=False,
    )
    if result.returncode not in fine:
        raise GitFailed(
            f"git {' '.join(args)} exited with status {result.returncode}:"
            f" {result.stderr.strip()[:300]}"
        )
    return result


def git(root: Path, *args: str) -> str:
    return run_git(root, args, (0,)).stdout


def git_says(root: Path, *args: str) -> bool:
    return run_git(root, args, (0, 1)).returncode == 0


def git_names(root: Path, asked: str, *args: str) -> list[str]:
    return git(root, asked, "-z", *args).split("\0")[:-1]


def git_states(root: Path, *args: str) -> dict[str, str]:
    fields = git_names(root, "diff", "--name-status", "--no-renames", *args)
    return dict(zip(fields[1::2], fields[::2]))


def git_merge(root: Path, first: str, other: str) -> tuple[str, list[str]]:
    told = run_git(root, (*MERGE, first, other), (0, 1)).stdout
    tree, *clashing = told.split("\0")[:-1]
    return tree, clashing


def from_home(text: str) -> Path:
    return Path(os.path.expanduser(text))


def same_place(one: Path, other: Path) -> bool:
    return one == other or one.exists() and other.exists() and one.samefile(other)


def place_in(root: Path, path: Path, folders: Iterable[str] = ("",)) -> str | None:
    known = [*folders]
    for around in (path, *path.parents):
        for folder in known:
            if same_place(around, root / folder):
                return (Path(folder) / path.relative_to(around)).as_posix()
    return None


def literal(path: str) -> str:
    return f":(literal){path}"


def read_input() -> Event:
    data: Event = json.load(sys.stdin)
    return data


def from_agent(data: Event) -> bool:
    return bool(data.get("agent_id"))


def project_dir(data: Event) -> Path:
    return Path(os.environ.get("CLAUDE_PROJECT_DIR") or data["cwd"])


def scratch_dir(data: Event) -> Path | None:
    value = data.get("scratchpad_dir")
    return Path(value) if value else None


def stamp_dir(data: Event) -> Path | None:
    scratch = scratch_dir(data)
    return scratch / "hook_stamps" if scratch else None


def first_time(data: Event, key: str) -> bool:
    stamps = stamp_dir(data)
    if stamps is None:
        return True
    stamps.mkdir(parents=True, exist_ok=True)
    mark = stamps / key.replace("/", "__").replace(" ", "_")
    if mark.exists():
        return False
    mark.touch()
    return True


def once(data: Event, blocks: Iterable[str]) -> list[str]:
    return [
        block for block in blocks if first_time(data, hashlib.sha256(block.encode()).hexdigest())
    ]


def clear_stamps(data: Event) -> None:
    stamps = stamp_dir(data)
    if stamps is not None and stamps.is_dir():
        shutil.rmtree(stamps)


def fitted(blocks: Iterable[str]) -> str:
    text = "\n\n".join(blocks)
    return text if len(text) < TEXT_LIMIT else text[: TEXT_LIMIT - len(CUT) - 1] + CUT


def unfiled(where: str, text: str) -> str | None:
    lines = [line.strip() for line in text.splitlines() if UNFILED.search(line)]
    return fitted([FILE_NOW.format(where=where), *lines]) if lines else None


def room_beside(blocks: Iterable[str]) -> int:
    return TEXT_LIMIT - 1 - len("\n\n".join([*blocks, ""]))


def emit_context(event: str, blocks: Iterable[str]) -> None:
    output = {"hookEventName": event, "additionalContext": fitted(blocks)}
    print(json.dumps({"hookSpecificOutput": output}))


def deny(reasons: Iterable[str], blocks: Iterable[str]) -> None:
    output = {
        "hookEventName": "PreToolUse",
        "permissionDecision": "deny",
        "permissionDecisionReason": "\n".join(reasons),
    }
    if blocks:
        output["additionalContext"] = fitted(blocks)
    print(json.dumps({"hookSpecificOutput": output}))
