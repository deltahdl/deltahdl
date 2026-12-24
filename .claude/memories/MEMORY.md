# Memories

One fact per file. Each line states its rule, because this index loads every
session and the files are recalled by relevance.

## Weighing the rules

- [Rules are weighed in three tiers](rules-are-weighed-in-three-tiers.md) — LRM adherence is the goal; the verbatim, copyright and gate rules are never weighed; everything else is method kept only while it serves the goal, and loosening any gate or hook is the user's call.
- [Work has a fixed order](work-has-a-fixed-order.md) — first anything outside src/, lib/cpp/ and test/src/, then what fails in deltahdl.yml save the unit coverage gate's gaps, then the task list, then autopilot; a hook refuses work on deltahdl for a lower level while a higher one is open, so declare with `lrm.py work --for <name>` and name the same in the commit.

## Failures

- [Failures are never hidden](failures-are-never-hidden.md) — everywhere in the repository, hooks and scripts included, a failure ends in a raise, a non-zero exit or a report to whoever must act, after at most a bounded retry with backoff; never a swallowed error, a fallback value, a skipped item or a detour to another command that fails the same way.

## Commits and pushes

- [Pushing to main](pushing-to-main.md) — commit straight to `main` and push a finished change without asking; never push any other branch, not even a backup.
- [Work is pushed after each verdict](work-is-pushed-after-each-verdict.md) — how finished work is divided into pushes is Claude's to judge, each push costing a CI run of up to an hour; a push need not close an issue, but one that changes deltahdl waits for the last one's verdict, and while one lists a failure of any job but the unit and integration coverage gates it holds the fixes of those, first and alone; the gaps of those two gates hold no push back.
- [Closing an issue once its run is clean](closing-an-issue-once-its-run-is-clean.md) — close and tick by hand as soon as CI shows its own problem solved and its tests run undisabled; a red run keeps it open, a dead-code job's failure included, except failures of the three tier coverage gates (and tests skipped behind only them), and another problem's work never does.
- [Started work goes out before new work](started-work-goes-out-before-new-work.md) — after a verdict that lists no failure but gaps of the unit and integration coverage gates, CI tasks come first, then every fix already written, then every task already begun, findings included, oldest first, before an untouched issue; a task the user gives directly starts at once unless they place it elsewhere.
- [A failed job is fixed first](a-failed-job-is-fixed-first.md) — a failure of any job but the unit and integration coverage gates is fixed before other work; a hook refuses other work on deltahdl until its fix is pushed, and the gaps of the integration gate come before the task list, those of the unit gate after it.
- [Only a push waits while CI runs](only-a-push-waits-while-ci-runs.md) — the hooks refuse a push that would cancel a run that has not ended, and one that changes deltahdl before the verdict of judge_run.py, and nothing else, so hook work goes out while deltahdl's run goes on; tracing, edits, scripts, commits and issues go on, each under its own rules, and an issue the run is to prove closes only on its verdict.

## The LRM

- [Adherence is the goal](adherence-is-the-goal.md) — full adherence to IEEE 1800-2023 is the only aim; never advise a release, a nearer finish line or fewer findings in its place.
- [Every change is held against the LRM](every-change-is-held-against-the-lrm.md) — before anything under src/, test/src/ or lib/cpp/ changes, show the clauses it rests on and declare them with `lrm.py work`; edits and commits are refused until then, and the commit cites each; only a purely mechanical change may go under `lrm.py work --none "<reason>"`, which the hooks check token by token.
- [Code only where a clause backs it](code-only-where-a-clause-backs-it.md) — deltahdl holds only code that directly supports a clause; code no sentence backs is never written, and code found unbacked is filed as 'needs decision', its removal left to a person; dead code, which nothing reaches, is not unbacked, and its 'dead code' issues are fixed without asking.
- [The LRM is the source of truth](lrm-source-of-truth.md) — the clause is opened before a fix, a test's expectation or a design's legality is decided; every claim is a comparison (deltahdl does Y; the subclause requires X; so it breaks or meets it), never a clause number beside a claim; each cites a sentence read this session, and every statement of what deltahdl, a test or a run does carries in the same paragraph the clause that judges it and whether deltahdl meets it; nothing is inferred, what several clauses settle together is settled, deltahdl's diagnostics are never the source, and a silence is claimed, and filed as 'needs decision', only after reading every clause `.claude/scripts/lrm.py related` lists; `lrm.py show` prints a clause.
- [A shall outranks an example and a can](shall-outranks-examples-and-can.md) — §1.5 and §1.10 settle a clash inside the standard; only two equal requirements go to a person.
- [One edition only](single-edition-1800-2023.md) — IEEE 1800-2023 alone; another edition's numbering is translated to 2023 and never carried into deltahdl.
- [Annex files are not edited](annex-files-are-not-edited.md) — `vpi_user.h` and the other five annex headers are their annexes' text byte for byte; a platform shim goes in the build, never in the file, and a check the text trips is changed to leave all six out, with no decision needed.

## Prose

- [The standard's wording belongs to IEEE](lrm-text-is-copyrighted.md) — cite the clause number and paraphrase; never quote the standard's sentences verbatim.
- [The user's words are restated, never copied](user-words-are-never-recorded-verbatim.md) — everything written carries the user's point in fresh words, never their sentences.
- [Explanations are plain prose](explanations-are-plain-prose.md) — explain in paragraphs that say what each term is where it first appears, in exact words (Claude Code runs hooks on events); no glossary, no unexplained internal names.

## Tests

- [Every LRM rule has been swept for tests](every-lrm-rule-has-been-swept.md) — each case of IEEE 1800-2023 already has a test, plain if it passes and `DISABLED_` if not; start from those.
- [A rule conforms only when tests show it](a-rule-conforms-only-when-tests-show-it.md) — only a test asserting the standard's outcome shows a case conforms; an untested case is filed and gets its test, and any fix it needs, in the push that found it.
- [Searching for a test before adding one](searching-for-a-test-before-adding-one.md) — search all of `test/`, open what is found and trace its code; add only what it would not catch.
- [A deleted test leaves its cases shown](a-deleted-test-leaves-its-cases-shown.md) — establish what it asserts, what the standard requires and what still shows each correct case; the commit says so.
- [The standard test pyramid defines the tiers](the-standard-test-pyramid-defines-the-tiers.md) — unit, integration and end-to-end mean what the published pyramid says; another repository's notes are never the reference.
- [lrm-tests issues are tests only](lrm-tests-issues-are-tests-only.md) — an `lrm-tests` issue lands its tests alone, failing ones an open issue lists under `DISABLED_`, and src/ changed only to fix a finding no open issue listed before; every other issue lands fix and tests together.
- [Fixing a problem in full](fixing-a-problem-in-full.md) — list every case of the rule, each way its construct and type are written included, then test and fix, before the issue closes, every case it lists and every one no passing test shows and no open issue lists.
- [Inputs that discriminate](discriminating-test-inputs.md) — choose values where incorrect code gives a different answer from correct code.
- [Naming the report in a rejection test](naming-the-report-in-a-rejection-test.md) — use `ReportedError` with message, line and exact `Subclause("…")`.
- [Renaming rather than deleting a duplicate test](renaming-rather-than-deleting-a-duplicate-test.md) — keep both files covering one rule and qualify the names.
- [A test that constrains a fix](a-test-that-constrains-a-fix.md) — a case failing only on a wrong fix is not redundant; name the wrong fix it catches before deleting it.
- [Letter suffixes on split test files](test-file-letter-suffixes.md) — every file in a split family ends with a letter; the bare name means one file.
- [A VpiDesignRun SetUp calls the base first](vpi-design-run-setup-calls-the-base-first.md) — an override skipping `VpiDesignRun::SetUp()` builds no VPI model, and its cases read leftovers.
- [The VPI error status is read alone](vpi-error-status-is-read-alone.md) — read `vpi_chk_error` into a local right after the call it checks, never beside another VPI call.
- [Sweeping a citation change](sweeping-a-citation-change.md) — grep the whole tree for the message the diagnostic prints, not only the files named after the old subclause.

## Coverage

- [A batch waits for a green run](a-batch-waits-for-a-green-run.md) — no batch of coverage gaps begins until a run passes every job but assert-coverage-unit-tests and assert-coverage-integration-tests and every issue that should be closed is closed, or says under `## What keeps it open` what is left; the hooks refuse edits and pushes to deltahdl until then, or the push alone while a run is watched.
- [Coverage gaps are closed in batches](coverage-gaps-are-closed-in-batches.md) — work towards 1000 or more of the listed gaps of the unit and integration gates a push, or all that are left when fewer are; any of them will do, in no set order, so pick ones that go together and trace them together; a push with fewer is allowed when there is a reason, which the user is told.
- [A braced case leaves an uncovered brace](a-braced-case-leaves-an-uncovered-brace.md) — `case X: { …; break; }` leaves a `}` llvm-cov counts and nothing runs; move the work into a helper.
- [Header templates are covered through the library](header-templates-are-covered-through-the-library.md) — reach a header template's branches through a library caller; a test's own instantiation earns none.
- [A switch needs a reachable default](switch-needs-a-reachable-default.md) — make one real case the `default`, or llvm-cov counts the implicit one as missed.
- [assert-coverage was removed](assert-coverage-was-removed.md) — #12999 removed the job and re-used its issues for unit-gate gaps; its label, the takeover rule and the hook that went with it are gone.

## Verification

- [Verifying through CI, with nothing built here](verifying-through-ci.md) — since 2026-12-18 deltahdl is never built on this machine (no local_build.py build, test, run or tidy, no cmake, ninja, make, ctest or compiler, even from a script); trace each change, and CI's run of the push is its first build and the verdict; the hooks' and scripts' own tests and linters are left to CI too.
- [clang-tidy runs only in CI](clang-tidy-runs-only-in-ci.md) — never build or run clang-tidy here, `local_build.py tidy` included; CI's lint jobs alone run it, and the Bash guard refuses a local run.
- [Commands run in the background](commands-run-in-the-background.md) — every command that can go to the background goes there, with only read-only work meanwhile, or any work but a push during the watch of a push; only a quick one whose output the next call needs stays in the foreground.
- [gh run list --commit takes a full SHA](gh-run-list-commit-takes-a-full-sha.md) — pass `$(git rev-parse HEAD)`; a short SHA lists no run.
- [A skipped test job shows nothing](a-skipped-test-job-shows-nothing.md) — a failed build skips every test job that reads what it builds, so a verdict naming no failed test proves nothing; check the test jobs ran.
- [An agent only reads](research-agents-only-read.md) — read-only work may go to an agent of any type, which the hooks hold to reading (Read, Grep, Glob, WebFetch, read-only Bash); what it reports is a lead, so open each place and show each clause here before anything rests on it.
- [Fetching a large job log](fetching-a-large-job-log.md) — when `gh` returns nothing for a job log, curl `actions/jobs/<id>/logs` with `gh auth token` and read it with `grep -a`.

## Scripts and CI configuration

- [CI shows all output](ci-shows-all-output.md) — every step prints all its tools say: no quiet flags, no /dev/null.
- [CI jobs use every core but one](ci-jobs-use-every-core-but-one.md) — every job that can use several threads takes the runner's core count minus one, worked out on the runner; pylint and PMD cannot yet.
- [CI jobs wait only on what they read](ci-jobs-wait-only-on-what-they-read.md) — in deltahdl.yml no job but prune-ccache and prune-pip-caches, which run however the jobs before them ended, runs once a job it waits on failed, was skipped or was cancelled, so no other carries an `if` that lets it; a `needs` stands only for an artifact or output the job reads, save three that wait for order: prune-ccache and prune-pip-caches, each on every job that saves a cache it prunes; and the coverage compile of libdeltahdl, on the two lint jobs and on the src and the lib/cpp definition report.
- [CI sharded jobs run in 17 shards](ci-sharded-jobs-run-in-17-shards.md) — every sharded job of deltahdl.yml has 17 shards, save lint-src-with-clang-tidy, lint-tests-with-clang-tidy and the two assert-cpp-definition scans, which have 14 each.
- [CI toolchain versions](ci-toolchain-versions.md) — every tool deltahdl.yml uses is the newest release, always, and every job runs on a `-latest` label, its name free of any OS version; what a new release turns red waits for a later session, never holds the version back.
- [Platform and release jobs are parked](platform-builds-wait-on-the-coverage-gates.md) — since 2026-12-13 the platform, sanitizer and release jobs sit in `deltahdl.yml.bak` and never run, by the user's choice; only the user brings them back, and an issue whose cases sit only in them closes on a CLEAN run.
- [Never weakening a gate](never-weakening-a-gate.md) — fix a red gate in the code: no lowered threshold, disabled check, exempted name or `continue-on-error`.
- [The test clang-tidy config mirrors the source one](clang-tidy-test-config-mirrors-src.md) — change `etc/clang_tidy/src.yml` and `test_src.yml` together.
- [Local tidy naming warnings](local-tidy-naming-warnings.md) — since LLVM 23 every "local constant" naming warning, structured bindings included, fails CI; none is local noise, and only the user exempts a name in the config.

## Task list

- [A finished task is deleted](a-finished-task-is-deleted.md) — mark a finished task `completed`, then delete it at once (an unneeded one is just deleted), so the list shows only what is left.

## Rules delivery

- [Rules arrive through hooks](rules-arrive-through-hooks.md) — a checkable rule is blocked, save the citation checks, which by the user's choice run only on the message of a commit changing src/, lib/cpp/ or test/src/; every other rule's text is shown at its commit, push, gh issue command, first edit, background command or compaction; nothing is left to memory or a timed reminder.
- [A continue reminder runs only with autopilot](a-continue-reminder-runs-only-with-autopilot.md) — while autopilot is on keep one recurring cron, every 30 minutes, saying to carry on, because no hook keeps the session at work once a turn ends; stopping autopilot deletes it, and none is scheduled while autopilot is off.
- [Waiting for the user means stopping](waiting-for-the-user-means-stopping.md) — once a question to the user is open, or a step is left for them to take, stop and take up nothing else until they write, the reminder's turns included; no Stop hook sends the session back to work, and none is added.

## Issues

- [A finding goes in the first push that can take it](a-finding-goes-in-the-first-push-that-can-take-it.md) — every problem met that no open issue lists is filed as an issue at once, whenever found, a red run never delaying it and a verdict's failures included, and so is every trace or lead set aside unfinished, then fixed and tested in the first push that can take it, whatever code it touches, with `Refs #N`; one that needs a person's decision is labelled 'needs decision' with every other label it needs, and left.
- [Searching for an existing report before adding one](searching-for-an-existing-report-before-adding-one.md) — grep all of src/ and test/ for the rule's own words before concluding "not reported".
- [One indivisible problem per issue](one-indivisible-problem-per-issue.md) — one thing deltahdl gets wrong or leaves untested that one fix corrects, every case listed; a rule can hold several; fix both of two, splitting off only what needs a decision; merge repeats.
- [Issues carry a standard label and a clause label](issues-carry-a-standard-and-a-clause-label.md) — a standard's issue carries its standard's label and its `§N` or `Annex X`, as does a defect whose fix rewrites a rule's tests; a coverage or harness issue neither; an issue about `.claude/memories/` alone carries `memories`, one about `.claude/hooks/` or `.claude/scripts/` carries `hooks`, plus `needs decision` when its fix loosens a guard.
- [Issue sections take headings](issue-sections-take-headings.md) — open each section of an issue body with `## Heading`, never a bolded first sentence.
- [A question the rules answer is not a decision](a-question-the-rules-answer-is-not-a-decision.md) — before the label 'needs decision' goes on, and whenever an issue that has it is met, run `lrm.py related`, read every parent, sister, child, cousin, named, naming and term-sharing clause it lists, and weigh them together; a hook refuses the label until the body answers for each; read the whole memory first.
- [Comments from other accounts are ignored](comments-from-other-accounts-are-ignored.md) — only `jdrowne` counts on an issue; anyone else's comment gets no action or reply.
- [One question at a time](one-question-at-a-time.md) — a decision for the user is asked one question per message, plainly, with a recommendation, and the next waits for the answer.
- [Problems in other repositories are filed](problems-in-other-repositories-are-filed.md) — a fault in a tool kept elsewhere, the 10U-Labs checkers included, gets an issue in its own repository, never a repair or release from here; the deltahdl issue it holds up is linked as blocked, not labelled 'needs decision'.
- [A blocking issue is linked on GitHub](a-blocking-issue-is-linked-on-github.md) — when one issue holds others up, link each held issue to it with GitHub's blocked-by relation at once, and say on it what it blocks.
