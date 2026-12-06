---
name: autopilot
description: Start, restart or stop the standing reminders and the loop that works through open issues. Use when the user says "start autopilot", "go autonomous on the subclauses", "go autonomous on issues above N", "go autonomous on the §5 issues", "go autonomous clause by clause", "go autonomous on issue N", "finish issue N", "stop autopilot", "reminders off", or asks to clear the reminders, to switch forms ("restart autopilot") or to finish the work in hand and take no more ("no loop", "finish this group and stop"). Takes "start bysubclause", "start byclause", "start byissuefloor <issue-number>", "start bylabel <label>", "start byissue <issue-number>", the same five after "restart", or "stop"; every start or restart form but `byissue` also takes `--skip-label <label>`, repeatable, and `--no-loop`.
---

# Autopilot

All work, reading, searching and filing included, happens in the session itself; `.claude/settings.json` denies the Agent and Workflow tools.

Each reminder holds one matter and fires every 15 minutes, per `.claude/memories/a-reminder-states-one-matter.md`; jobs sharing a minute are told apart by prompt. What the user instructs is done at once and in full, whatever a reminder says.

## The standing reminders

Every form schedules these.

| Cron | Prompt |
| --- | --- |
| `0,15,30,45 * * * *` | `REMINDER: Close an issue, ticking its cases, as soon as CI shows its own problem solved: the runs of the push that finished it are clean, a failed coverage gate counting as clean unless it reports a line the push added or fails its own check, and every test the issue lists runs under its plain name; a red run keeps it open, and work that belongs to another problem never does.` |
| `0,15,30,45 * * * *` | `REMINDER: Before pushing, read each function the change writes or grows against the limits in etc/clang_tidy/src.yml: at most 50 statements, 4 levels of nesting, 5 parameters, 200 lines and a cognitive complexity of 15.` |
| `1,16,31,46 * * * *` | `REMINDER: ~/IEEE 1800-2023.pdf is the source of truth for SystemVerilog.` |
| `1,16,31,46 * * * *` | `REMINDER: Name each issue a commit works on with Refs #N on its own line, and word the message so that no #N follows fix, fixes, fixed, close, closes, closed, resolve, resolves or resolved.` |
| `2,17,32,47 * * * *` | `REMINDER: sv-tests was written against ~/IEEE 1800-2017.pdf, so its tags and file names carry 2017 clause numbers: read the 2017 edition only to learn what such a number meant there, resolve it to the 2023 clause, and let no 2017 number, wording or rule reach deltahdl's code, reports or tests.` |
| `3,18,33,48 * * * *` | `REMINDER: ~/IEEE 1800.2-2020.pdf is the source of truth for UVM.` |
| `4,19,34,49 * * * *` | `REMINDER: Every section of ~/IEEE 1800-2023.pdf has been swept and a test written for each case of each rule it states: a plain name passes, and DISABLED_ marks what deltahdl does not yet do, so take a case's test to be under test/ already.` |
| `5,20,35,50 * * * *` | `REMINDER: Before proposing or adding a test, search all of test/ for one that already shows the case, open it, trace the code it runs, and add yours once you can name what it would catch that the existing one would not.` |
| `6,21,36,51 * * * *` | `REMINDER: Before deleting or weakening a test, establish what it asserts, what the standard requires and which remaining test shows each of its correct cases, and say so in the commit that removes it.` |
| `6,21,36,51 * * * *` | `REMINDER: Put each new test in the lowest tier of the test pyramid that can show its case: a unit test when it needs no real file, program, shared library or network connection, an integration test when its subject uses one of them, and an end-to-end test only for a run of the whole deltahdl program from its command line.` |
| `7,22,37,52 * * * *` | `REMINDER: While anything runs in the background, whether a CI run, a sweep of gh calls or any other command, act on its result only once its notification arrives, carry on meanwhile with work that does not depend on it, and file an issue, or do what the user instructs, at any time and at once.` |
| `8,23,38,53 * * * *` | `REMINDER: Start a background command as the last call of a turn.` |
| `9,24,39,54 * * * *` | `REMINDER: A case of the rule in hand goes on the issue of the problem it falls in, and every open issue of that rule joins the push in hand, the fix growing to correct its cases too.` |
| `10,25,40,55 * * * *` | `REMINDER: Put a finding in the push when it falls under a subclause the push is solving or its fix goes through code the push changes, filing it as an issue that the push then finishes, and file every other finding.` |
| `11,26,41,56 * * * *` | `REMINDER: File one issue per problem, one thing deltahdl gets wrong or leaves untested that one fix corrects, listing every case that fix corrects, whether under a rule of a standard or in deltahdl itself, such as a coverage gap.` |
| `12,27,42,57 * * * *` | `REMINDER: Label an issue of a standard with both the standard it falls under (IEEE 1800-2023, IEEE 1800.2-2020 or IEEE 1735-2023) and its clause in that standard (§N or Annex X), creating the clause label first when the repository has none; an issue about deltahdl itself takes neither.` |
| `13,28,43,58 * * * *` | `REMINDER: Write each case's test before its fix and trace through the code why it fails: it fails for the reason its issue names, or it has found another defect, which joins the push when it is related to the issues the push is solving and is filed otherwise, before the fix is designed.` |
| `13,28,43,58 * * * *` | `REMINDER: When a run of your push is red, read each failing test's expected and actual values in gh run view --log-failed, trace each through the code to the line that produced the actual value, and fix them all in a push of its own before any other work.` |
| `14,29,44,59 * * * *` | `REMINDER: Check a change by reading it before the push, and let the CI run of the push build, test and judge all of it.` |
| `2,17,32,47 * * * *` | `REMINDER: Keep the task list current with TaskCreate and TaskUpdate: add a task when it arises, mark each one as it starts and finishes, rewrite or remove one whose shape changed or that turned out unneeded, and delete finished ones, so the list says what is left to do.` |
| `3,18,33,48 * * * *` | `REMINDER: Before fixing an issue of a standard, list every case of the rule it documents: each form the rule allows and each form it forbids, written in every place the standard lets that form appear (a module, interface, program, checker, package, class, generate block, task or function, or the compilation unit, as applies) with every kind of operand or type the rule names, and in each way the construct and its type can be written where their handling could differ (a keyword, a typedef, a type written in place, a parameter or a type reference, and a name reached directly, hierarchically, through a package or through a class handle).` |
| `4,19,34,49 * * * *` | `REMINDER: Make deltahdl pass the test of every case an issue lists in the same push, with the test showing a forbidden form reported beside one showing the nearest allowed form accepted without a report.` |
| `11,26,41,56 * * * *` | `REMINDER: When a problem needs an issue, take an open issue labelled assert-coverage, preferring one that names the same source file, and give it the new problem's title, body and labels in place of filing a fresh one, since deltahdl.yml's assert-coverage job is being retired.` |
| `7,22,37,52 * * * *` | `REMINDER: Wherever a command, script or background watcher names a commit, give it the full 40-character SHA from git rev-parse, never the short hash a push or log prints, and check each one already running, stopping and restarting any that holds a short hash, since gh run list --commit and the runs API match only the full SHA and a short one finds no run.` |

## The loop reminders

Every form also schedules its loop command on `5,20,35,50 * * * *` and the table after it; the flags reshape them as Start says.

`start bysubclause`:

```text
REMINDER: Run gh issue list --state open --limit 10000 --json number,title --jq 'map(select(.title | test("^Satisfy IEEE 1800-2023 §([A-Z]|[0-9]+)(\\.[0-9]+)*$")) | .subclause = (.title | ltrimstr("Satisfy IEEE 1800-2023 §"))) | sort_by((.subclause | split(".") | map(tonumber? // .)), .number) | (first.subclause // "" | split(".") | first) as $c | map(select(.subclause | split(".") | first == $c)) | .[] | "§\(.subclause) #\(.number)"' for the lowest subclause with an open issue tracking it, followed by the other open subclauses of its clause, each with its issue's number. Read the issue of every subclause it names and work the group that holds the first of them; when it closes, the same command names the next. The open issues the command does not name are not this loop's work.
```

`start byclause`:

```text
REMINDER: Run gh issue list --state open --limit 10000 --json number,title,labels --jq 'map({number, title, labels: [.labels[].name]}) as $all | ($all | map(select(.labels == []))) as $bare | if ($bare | length) > 0 then {label: null, issues: $bare} else first(("IEEE 1800-2023", "IEEE 1800.2-2020", "IEEE 1735-2023") as $s | ($all | map(select(.labels | index([$s])))) as $std | ($std | map(.labels[] | select(test("^§[0-9]+$")) | ltrimstr("§") | tonumber) | min | if . then "§\(.)" else null end) as $c | ($std | map(.labels[] | select(test("^Annex [A-Z]$"))) | min) as $a | ($c // $a) as $l | select($l) | {standard: $s, label: $l, issues: ($std | map(select(.labels | index([$l]))))}) // null end' for the open issues that carry no label at all while any does, and otherwise for the open issues of the first standard, in the order IEEE 1800-2023, IEEE 1800.2-2020, IEEE 1735-2023, whose issues carry a clause label, and of the lowest numbered clause that labels one of them, or, when none carries the label of a numbered clause, of the first annex in letter order that labels one; work every Reconcile issue in the list first, as the autopilot skill's section on Reconcile issues says, then the rest, a group at a time, and run the same command again when a group closes. The open issues the command does not list are not this loop's work.
```

`start byissuefloor <issue-number>`:

```text
REMINDER: Run gh issue list --state open --limit 10000 --json number,title,labels --jq 'map(select(.number > {X}) | {number, title, labels: [.labels[].name]}) | sort_by((if .labels == [] then 0 elif any(.labels[]; test("^(§[0-9]+|Annex [A-Z])$")) then 1 else 2 end), ([.labels[] | select(test("^§[0-9]+$")) | ltrimstr("§") | tonumber] | min // 1000), ([.labels[] | select(test("^Annex [A-Z]$"))] | min // ""), (.title | startswith("Reconcile ") | not), ([.title | capture("^(§|Annex )(?<s>([A-Z]|[0-9]+)(\\.[0-9]+)*)").s | split(".") | map(tonumber? // explode[0])] | first // [1000000]), .number)' for the open issues above #{X}, those carrying no label first, then those carrying a clause label, by lowest numbered clause and then annex letter, each clause's Reconcile issues ahead of its others and those others in the order of the subclause their titles begin with, then the rest; work them in that order, each Reconcile issue as the autopilot skill's section on Reconcile issues says, and the others a group at a time, and run the same command again when a group closes. The issues at or below #{X} are a person's to take rather than this loop's.
```

`start bylabel <label>`:

```text
REMINDER: Run gh issue list --state open --label '{L}' --limit 10000 --json number,title,labels --jq 'map({number, title, labels: [.labels[].name]}) | sort_by((if .labels == ["{L}"] then 0 elif any(.labels[]; test("^(§[0-9]+|Annex [A-Z])$")) then 1 else 2 end), ([.labels[] | select(test("^§[0-9]+$")) | ltrimstr("§") | tonumber] | min // 1000), ([.labels[] | select(test("^Annex [A-Z]$"))] | min // ""), (.title | startswith("Reconcile ") | not), ([.title | capture("^(§|Annex )(?<s>([A-Z]|[0-9]+)(\\.[0-9]+)*)").s | split(".") | map(tonumber? // explode[0])] | first // [1000000]), .number)' for the open issues labelled '{L}', those carrying no other label first, then those carrying a clause label, by lowest numbered clause and then annex letter, each clause's Reconcile issues ahead of its others and those others in the order of the subclause their titles begin with, then the rest; work them in that order, each Reconcile issue as the autopilot skill's section on Reconcile issues says, and the others a group at a time, and run the same command again when a group closes. The open issues without the label '{L}' are not this loop's work.
```

`start byissue <issue-number>`, which names its issue and so runs no command to find one:

```text
REMINDER: Work issue #{X}, as the autopilot skill's section on Reconcile issues says when it is one, and otherwise as one group that gathers every open issue of its subclause, every open issue whose fix goes through code another fix in the group changes or extends, and every issue the standing reminders bring into its push. No other issue is this loop's work.
```

| Cron | Prompt |
| --- | --- |
| `6,21,36,51 * * * *` | `REMINDER: Before solving an issue the loop's command lists, read the title of every listed issue carrying the first one's clause label, and the body of each that shares a subclause or names the same code as another, and sort them into groups, putting in one group the issues of one subclause and every issue whose fix goes through code another's fix changes or extends.` |
| `7,22,37,52 * * * *` | `REMINDER: Take the first group whole as one piece of work, adding to it any other listed issues you choose.` |
| `8,23,38,53 * * * *` | `REMINDER: Push the group in hand whole, in one commit or several, once every issue in it is done: the push finishes every issue of the group, and only a red-run fix or a change the user asks for may finish none.` |
| `9,24,39,54 * * * *` | `REMINDER: Keep each issue to one problem, one thing deltahdl gets wrong or leaves untested that one fix corrects: split an issue holding more whenever you find it does, so that the issues it becomes together list every case it listed, and merge one that repeats another open issue.` |
| `10,25,40,55 * * * *` | `REMINDER: Continue autonomously, unless you need human feedback about ANYTHING, not just about what to take next.` |
| `11,26,41,56 * * * *` | `REMINDER: When an issue needs human feedback, rewrite its title if necessary and its body, label it 'needs decision', and move on to the next issue.` |
| `12,27,42,57 * * * *` | `REMINDER: Before working on an issue, check that it is up to date, and correct its title, body and labels where it is not.` |
| `13,28,43,58 * * * *` | `REMINDER: When the loop's command lists no issue and no push of this loop still awaits its CI runs or the closing of an issue it finished, end autopilot as the autopilot skill's Stop section says: call CronList, then CronDelete every job it returns.` |
| `14,29,44,59 * * * *` | `REMINDER: Before labeling an issue with 'needs decision', assess the issue against the sources of truth to determine whether it truly needs a decision.` |

## Start and restart

`start` alone is `bysubclause`, `start <issue-number>` is `byissuefloor`, and `start §5` is `bylabel`. `restart` takes the same forms and flags.

- `--skip-label <label>`, once per label, quoted when it holds a space: put `map(select(all(.labels[]; .name != "<label>"))) |` and a space at the start of the loop command's `--jq` program, adding `labels` to its `--json` fields where missing (`bysubclause`), and append `An issue labelled '<label>' is left to a person, whatever else it carries.` to that reminder. Never filter with `--search`, which returns at most 1000 issues.
- `--no-loop`: finish the work in hand, the group being worked with every issue that joined it or, at a fresh start, the first group the command names, then take no other issue. Append `Autopilot has dropped its loop: once the group in hand and every issue that joined it are closed, take no other issue this command lists.` to the loop command, after any `--skip-label` sentence, and replace the reminder on `13,28,43,58 * * * *` that ends autopilot with `REMINDER: When the loop's command lists no issue, or the group in hand when autopilot dropped its loop is closed with every issue that joined it, and no push of this loop still awaits its CI runs or the closing of an issue it finished, end autopilot as the autopilot skill's Stop section says: call CronList, then CronDelete every job it returns, and take on no new issue after it.`
- `byissue <issue-number>` takes neither flag, since the user chose its issue and it works that one group. It schedules its reminder in place of a loop command, leaves out the loop table's reminder on `6,21,36,51 * * * *`, whose grouping its own reminder states, and replaces the reminder on `13,28,43,58 * * * *` that ends autopilot with `REMINDER: When issue #{X} is closed with every issue its group gathered, and no push of this loop still awaits its CI runs or the closing of an issue it finished, end autopilot as the autopilot skill's Stop section says: call CronList, then CronDelete every job it returns, and take on no new issue after it.`

Then:

1. Run the loop command once, or under `byissue` read its issue's state with `gh issue view <issue-number> --json state`. If it lists no issue, or the issue is closed, do what Stop says, schedule nothing and report that autopilot ended.
2. Call `CronList`. On `start`, `CronDelete` each stale job: a `REMINDER:` prompt no form here gives on that cron, and any loop command or end reminder on `13,28,43,58 * * * *` other than this form's under its flags, together with, under `byissue`, the loop table's reminder on `6,21,36,51 * * * *`. On `restart`, `CronDelete` every job that is not exactly one of this form's reminders: another prompt, another cron, or a second copy.
3. `CronCreate` with `recurring: true` each of the form's reminders not yet scheduled, substituting the number for `{X}` or the label for `{L}`.
4. Begin the command's first issue, or, under `--no-loop`, the work in hand, or, under `byissue`, its issue.

## Reconcile issues

An issue titled `Reconcile deltahdl against <section> of IEEE 1800-2023 (<title>)` covers one section of the table of contents read to two levels, and its body defines its rules and cases. A loop works a clause's Reconcile issues before its other issues, one at a time in section order, by reading and filing only, and closes each without a commit:

1. **List.** Read every page of the section, one per Read call, and write each rule it states and each case of it to `<scratchpad>/reconcile/N_rules.md`. A rule is a stated requirement: a syntax production or a restriction on it, a "shall" or "shall not", an observable result (value, type, width, order, elaboration outcome, or VPI object, relation or property), a required error or a permission. A rule the section only refers to is marked with, and belongs to, the clause that states it. A case is one allowed or forbidden form, each forbidden one beside its nearest allowed form, in each place, kind of operand or type, and way of naming where the outcome could differ.
2. **Find.** Search all of `test/` for each case by source text, diagnostic wording and subclause, and open the test to confirm it exercises that case and asserts the standard's outcome. Record the test, none, or a wrong outcome.
3. **File.** For each rule with a case that has no test or a wrong one, do step 4 of the issue's body: reopen and rewrite the issue of the case's problem, or file one per problem, listing every case its fix corrects, ticked with its test or not, labelled exactly `IEEE 1800-2023` and the rule's own clause label.
4. **Record.** Add step 5's `## Rules` section to the body; a rule names its tests only when every case has one, and otherwise its issues.
5. **Close** the Reconcile issue.

## Other issues

They are never solved alongside a Reconcile issue. Before taking any, read every listed issue carrying the first one's clause label, by title and, where subclauses or code overlap, by body, and group them: one group per subclause, with every issue whose fix goes through code another's fix changes. Take the first group whole; other listed issues may join it. Under `byissue`, which lists nothing, its issue's group gathers open issues as its reminder says.

Fix each issue for every case of its problem, test first (`.claude/memories/fixing-a-problem-in-full.md`, `searching-for-a-test-before-adding-one.md`): trace each test through the code to see it fail for the reason the issue names; one failing otherwise is a finding (`a-finding-joins-the-push-or-is-filed.md`). Push the group whole, in one commit or several, once every issue in it is done, with `Refs #N` and no closing keyword (`a-push-closes-at-least-one-issue.md`); tick and close each finished issue by hand once its runs are clean (`closing-an-issue-once-its-run-is-clean.md`); split an issue holding more than one problem as soon as that is found (`one-indivisible-problem-per-issue.md`).

## Stop

Call `CronList`, then `CronDelete` every job.

A form also stops itself once its loop command lists no issue, or, under `--no-loop`, once the work in hand is closed, or, under `byissue`, once its issue's group is closed, and no push still awaits its CI runs or an issue's closing, as the reminder on `13,28,43,58 * * * *` says. After `stop`, or the own end of a `--no-loop` or `byissue` run, take on no new issue: not a listed one, one filed or labelled during the run, a finding, or a still-open issue that joined a push. Report what the run finished and left open, and wait for the user.
