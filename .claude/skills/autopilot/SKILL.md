---
name: autopilot
description: Start, restart or stop the loop that works through open issues. Use when the user says "start autopilot", "go autonomous on the subclauses", "go autonomous on issues above N", "go autonomous on the §5 issues", "go autonomous on the issues without labels", "go autonomous clause by clause", "go autonomous on issue N", "finish issue N", "stop autopilot", or asks to switch forms ("restart autopilot") or to finish the work in hand and take no more ("no loop", "finish this group and stop"). Takes "start bysubclause", "start byclause", "start byissuefloor <issue-number>", "start bylabel <label>", "start bynolabel", "start byissue <issue-number>", the same six after "restart", or "stop"; every form takes `--skip-label <label>`, repeatable, and every form but `byissue` takes `--no-loop`.
---

# Autopilot

Every edit, commit and push happens in the session itself. Read-only work may go to an agent of any type, which the hooks hold to reading, and what it reports is opened and checked here before anything rests on it (`.claude/memories/research-agents-only-read.md`); `.claude/settings.json` denies the Workflow tool. What the user instructs is done at once and in full.

A problem found before the push in hand goes out is fixed in that push and gets no issue. One found after a push has gone out is filed at once and fixed in the next push. One that needs a person's decision is filed whenever it is found, labelled `needs decision` together with every other label it needs, and left until it is decided (`.claude/memories/a-finding-goes-in-the-first-push-that-can-take-it.md`).

## How it runs

While autopilot is on, one continue reminder is kept scheduled, and none once it stops (`.claude/memories/a-continue-reminder-runs-only-with-autopilot.md`). Hooks in `.claude/settings.json` deliver its rules at the moment each applies, per `.claude/memories/rules-arrive-through-hooks.md`:

- **The loop.** The Stop hook, `.claude/hooks/autopilot.py hook-stop`, acts only while `<scratchpad>/autopilot.json` exists. While a background command runs it lets the turn end, so the session waits for the notification. Otherwise it runs the form's end check. While work is left it continues the session with the form's loop text. It turns autopilot off by deleting the state file, and asks for the closing report, in two cases: once nothing is left, and once every issue left is blocked, through GitHub's blocked-by links, by an open issue labelled `needs decision` or a skipped label. In the second case the report names what each issue waits on. The end check reads only the issues its form lists, so in both cases any finding `push_state.md` still lists, such as one filed after the last push went out, is fixed and pushed before the report. No watcher is kept running only to hold a turn open, since a running command keeps the end check from running.
- **Commits, pushes and `gh`.** `.claude/hooks/guard_bash.py` blocks a commit or push whose message closes an issue by keyword or names one without a `Refs #N` line, or whose change adds a comment, leaves a C++ file unformatted or takes one past 1000 lines, and any `gh` command that names a short SHA. It also blocks a `gh issue create` for deltahdl without the `needs decision` label while the next push is being worked on. After a red verdict it refuses a push to `main` whose commits leave out any failure the verdict listed. It shows the commit rules at every commit and push, the issue rules at `gh issue` commands, the closing rules at `gh issue close`, and the test or source rules at the first write to each file under `test/src/` or `src/`.
- **Edits, waits and compactions.** `.claude/hooks/guard_edit.py` shows the test or source rules at the first edit of each file; `.claude/hooks/after_background.py` shows the waiting rules after each background command; `.claude/hooks/session_compact.py` restates the loop text and `<scratchpad>/push_state.md` after a compaction.
- **Every change held against the standard.** Before anything under `src/`, `test/src/` or `lib/cpp/` changes, the clauses it rests on are shown whole with `lrm.py show` and declared with `lrm.py work`. Until then `guard_edit.py` refuses the edit and `guard_bash.py` refuses a shell write there. A commit touching those paths must cite every declared clause, and it uses the declaration up. A purely mechanical change resting on no clause is declared with `lrm.py work --none "<reason>"`, and its commit carries `No clause: <reason>` and passes `.claude/hooks/mechanical.py`.
- **The task list.** A finished task is marked completed and then deleted, so the list shows only the work that is left. `.claude/hooks/guard_task.py hook-post` records each task marked completed and says to delete it. Its `hook-stop` won't let the turn end while one is still in the list.

Keep `<scratchpad>/push_state.md` current: what each pending push holds (its files, issues, findings and commit message file), each finding not yet fixed with its issue if it has one, what is pushed and awaiting its run, and what comes next.

## Start and restart

`start` alone is `bysubclause`, `start <issue-number>` is `byissuefloor`, `start §5` is `bylabel`, and `start` on the issues without labels is `bynolabel`, which ends once no open issue is without one. `restart` takes the same forms and flags and replaces the state.

1. Under `byissue`, read its issue's state with `gh issue view <issue-number> --json state`; when it is closed, report that and stop.
2. Write the state: `python3 .claude/hooks/autopilot.py start --scratch <scratchpad> --form <form>`, with `--issue N` for `byissue`, `--floor N` for `byissuefloor`, `--label L` for `bylabel`, one `--skip-label L` per skipped label, and `--no-loop`. Schedule the continue reminder its output describes, unless `CronList` already shows it.
3. Run `python3 .claude/hooks/autopilot.py show --scratch <scratchpad>`. When it reports no work left, run its `stop` and report that autopilot ended.
4. Begin the first issue the form names, or under `byissue` its issue.

When a `byissue` or `--no-loop` run chooses its group, or an issue joins that group later, record each issue with `python3 .claude/hooks/autopilot.py group --scratch <scratchpad> N…`. The end check then waits until every recorded issue is closed or carries a skipped label.

## Reconcile issues

An issue titled `Reconcile deltahdl against <section> of IEEE 1800-2023 (<title>)` covers one section of the table of contents read to two levels, and its body defines its rules and cases. A loop works a clause's Reconcile issues before its other issues, one at a time in section order, and fixes in full what the reading finds. Where an issue's body says to file an issue for a case, the case is fixed instead, as step 3 says:

1. **List.** Read the section with `python3 .claude/scripts/lrm.py show <clause>`, the section and each of its subclauses in turn, one clause or part per call and never cut with head, tail or grep, so the reading itself counts as shown for the citations of the fixes and of step 4. `lrm.py` prints the PDF's text, with literal tokens and raised or lowered type marked, and names the PDF pages each part comes from; a figure, a table's ruling or a symbol drawn as a picture is not in the text, so read those pages with the Read tool. Write each rule it states and each case of it to `<scratchpad>/reconcile/N_rules.md`. A rule is a stated requirement: a syntax production or a restriction on it, a "shall" or "shall not", an observable result (value, type, width, order, elaboration outcome, or VPI object, relation or property), a required error or a permission. A rule the section only refers to is marked with, and belongs to, the clause that states it. A case is one allowed or forbidden form, each forbidden one beside its nearest allowed form, in each place, kind of operand or type, and way of naming where the outcome could differ.
2. **Find.** Search all of `test/` for each case by source text, diagnostic wording and subclause, and open the test to confirm it exercises that case and asserts the standard's outcome. Record the test, none, or a wrong outcome.
3. **Fix.** For each case that has no test or a wrong one, write the test the standard calls for, and fix deltahdl where it fails. A case an open issue already lists is left to that issue. File only a case that needs a decision, labelled `needs decision`, `IEEE 1800-2023` and the rule's own clause label. The fixes go out in one push, in commits naming the Reconcile issue with `Refs #N`.
4. **Record.** Add a `## Rules` section to the body, naming beside each rule its tests and any open issue that still lists a case of it.
5. **Close** the Reconcile issue once that push's run is clean, or at once when the section needed no fix.

## Other issues

They are never solved alongside a Reconcile issue. Every form orders them the same way, whatever their labels, by tracing, never bounded by a subclause or a clause label: after the first issue comes each issue of the form's list whose fix goes through code already in hand or shares its source or test files, since one local build covers them, then the rest in list order.

Two forms need more than their list shows. `bysubclause` and `byclause` list one clause at a time, so the tracing goes on into the clauses they will list next, leaving out a clause with an open Reconcile issue. `byissue` has no list, so the issues worked beside it are chosen from the open issues that carry every label its issue does, clause labels aside, or no label when its issue has none, ordered as `byissuefloor` orders them.

Every finding is fixed as soon as it is made, whatever code its fix goes through, and is written in `<scratchpad>/push_state.md` the moment it is made. One made while no push awaits its verdict is fixed with no issue. One made after a push has gone out, while its run is awaited or from what the run shows, is filed at once, and its issue is worked first, ahead of whatever the form's list holds, after the fixes of a red run. Under `byissue` or `--no-loop`, record that issue with `autopilot.py group`. A new case of a problem an open issue holds is added to that issue, which is worked next unless it is labelled `needs decision` or carries a skipped label. Write in `<scratchpad>/push_state.md` what each push holds and what is worked next; under a looping form do not record issues with `autopilot.py group`, whose end check would then stop the loop once they close.

Fix each issue for every case of its problem, test first (`fixing-a-problem-in-full.md`, `searching-for-a-test-before-adding-one.md`), each issue's work in commits of its own naming it with `Refs #N` and no closing keyword. Fix each finding the same way, in commits of its own. When it has no issue, they name none and say what deltahdl did, what the clause requires and what it does now. Once the last push's verdict is in, push every commit made since whose local build and tests pass (`work-is-pushed-after-each-verdict.md`): a push need not finish an issue or carry a group of them.

Watch each push with `python3 .claude/scripts/judge_run.py "$(git rev-parse HEAD)"` in the background, as the last call of the turn, and push again only once its verdict is in. While it runs, do only read-only work: trace the next issue, plan its tests, file findings and trace their fixes.

- **CLEAN**: tick and close each finished issue (`closing-an-issue-once-its-run-is-clean.md`).
- **RED, EARLY**: trace each failure at once, then judge the whole run with `judge_run.py --whole <sha>` before pushing the fix.
- **RED**: fix every failure it reports in the next push, before any other work goes out, a failure or coverage gap it names as still open included, whichever push that was first charged to. A finding filed while the run was awaited, or made while fixing them, goes in that push too; the failures themselves are not filed. The commit that fixes a failure names it as the verdict's closing list writes it, and `guard_bash.py` refuses the push until every one is named.
- **SUPERSEDED**: judge the newer push's run instead.
- **NO RUN**: a workflow that watches a file the push changed started no run of it. Close no issue; while `main` is still at the pushed commit, start each workflow it names with `gh workflow run <file> --ref main` and judge again, and report to the user one that still starts no run.
- **TESTS DID NOT PASS**: a test job failed behind a failure the judge excuses, or was skipped behind one other than the three tier coverage gates and `assert-cpp-definition-is-used-in-src`; a run whose only failures are those four is CLEAN even with test jobs skipped behind them. Close no issue; make the excused failures it lists pass where the code can, and report to the user one that is a gate the user is deciding about.

Fix every problem of an issue found holding more than one in the push that works it, and split off only one that needs a decision (`one-indivisible-problem-per-issue.md`).

## Stop

Run `python3 .claude/hooks/autopilot.py stop --scratch <scratchpad>`, then call `CronList` and `CronDelete` every job it shows, the continue reminder included. Schedule no reminder of any kind until autopilot starts again. Do the same when the Stop hook reports the run finished or stopped.

After `stop`, or once the Stop hook reports the run finished or stopped, take on no new issue: not a listed one, one filed or labelled during the run, or a still-open issue that joined a push. Findings are the exception: when the Stop hook ended the run, first fix and push every one `push_state.md` still lists, filed or not, save one that needs a decision. When the user ended it, stop there, and name each unfixed finding in the report, with the case that shows it. Report what the run finished and left open, and wait for the user.
