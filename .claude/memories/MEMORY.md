# Memories

One fact per file. Each line states its rule, because this index loads every
session and the files are recalled by relevance — see [recording-what-a-session-learns](recording-what-a-session-learns.md).

## Commits and pushes

- [Pushing to main](pushing-to-main.md) — commit straight to `main` and push a finished change without asking.
- [Commits in a push are the session's choice](commits-in-a-push-are-the-sessions-choice.md) — one commit or several, pushed when you choose; each run page lists them through `summarize-commits`.
- [Staging explicit paths](git-add-explicit-paths.md) — never `git add -A` or `git add .`; name every path.
- [git add stages nothing when one pathspec misses](git-add-all-or-nothing-pathspecs.md) — never name to `git add` a path neither on disk nor in the index; it then stages none.
- [Reading the index back](reading-the-index-before-committing.md) — `git status --porcelain` between staging and committing, every time.
- [A push closes at least one issue](a-push-closes-an-issue.md) — it finishes one and as many more as its work completes; its commits may be steps that finish nothing; only a red-run fix or a change the user asks for may finish none.
- [A commit body is left unwrapped](commit-body-left-unwrapped.md) — each body paragraph on one line, never broken at a column; read it back with `git log -1` before pushing.
- [Closing keywords](closing-keywords.md) — nine words close an issue from anywhere in a message; no commit writes one, each issue it works on is `Refs #N` on its own line.
- [Closing an issue once its run is clean](closing-an-issue-once-its-run-is-clean.md) — close and tick by hand as soon as CI shows its own problem solved and its tests run undisabled; a red run, coverage gates aside, keeps it open, and another problem's work never does.
- [A revert does not reopen](a-revert-does-not-reopen.md) — reopen by hand with `gh issue reopen` after reverting the commit that fixed it.
- [No CI-skip directives](no-ci-skip-in-commit-messages.md) — never suppress a run from a commit message; the `on:` triggers already decide.
- [Sharing code a change mirrors](sharing-code-a-change-mirrors.md) — share two bodies or tests a change makes equal before pushing; CPD refuses 100 identical tokens.
- [No comments in any file](no-comments-in-any-file.md) — only clang-format's namespace end comments, the six annex headers and inputs whose comment is tested; the why goes in the commit.
- [The module's own terms](module-terms-in-descriptions.md) — write about module M so a reader who has never heard of its callers understands it.
- [New struct members go last](new-struct-members-go-last.md) — tests brace-initialize AST structs by position, so a member inserted earlier shifts them and breaks the build.
- [Per-module elaboration tables are listed twice](per-module-elaboration-tables-are-listed-twice.md) — a new `Elaborator` table goes in `ResetItemElaborationState` and `ItemElaborationStateSaver`.
- [Names say what a thing does](names-say-what-a-thing-does.md) — never a clause, table, figure or annex number or a bare serial.

## Formatting and prose

- [Annex files are not edited](annex-files-are-not-edited.md) — `vpi_user.h` is Annex K.2's text byte for byte; a platform shim goes in the build, never in the file.
- [Accuracy over fitting a column](prose-length-over-column-fitting.md) — never buy a shorter line with a less accurate word; move the text instead.
- [The user's words are restated, never copied](user-words-are-never-recorded-verbatim.md) — everything written carries the user's point in fresh words, never their sentences.

## The LRM

- [Adherence is the goal](adherence-is-the-goal.md) — full adherence to IEEE 1800-2023 is the only aim; never advise a release, a nearer finish line or fewer findings in its place.
- [The LRM is the source of truth](lrm-source-of-truth.md) — check every non-cosmetic change, and every statement of what a clause requires, against the clause; the standard beats the linter.
- [A shall outranks an example and a can](shall-outranks-examples-and-can.md) — §1.5 and §1.10 settle a clash inside the standard; only two equal requirements go to a person.
- [One edition only](single-edition-1800-2023.md) — IEEE 1800-2023 alone; another edition's numbering is translated to 2023 and never carried into deltahdl.
- [No local paths in code or workflows](no-local-paths-in-code-or-workflows.md) — outside `.claude/`, write `IEEE 1800-2023`, never the path `~/IEEE 1800-2023.pdf`.
- [A library is not a standard](a-library-is-not-a-standard.md) — a construct UVM or sv-tests writes against 1800-2023 is reported, never held for a person.
- [The standard's wording belongs to IEEE](lrm-text-is-copyrighted.md) — cite the clause number and paraphrase; never quote the standard's sentences verbatim.
- [One LRM page per call](reading-the-lrm-one-page-per-call.md) — one `Read` page per tool call, waiting for each; batching blocks every result in the turn.
- [Never convert the LRM to text](not-converting-the-lrm-to-text.md) — `extract_text()` spends the same budget, and `pdftotext` loses the structure.
- [Standard names listed explicitly](standard-names-listed-explicitly.md) — list and match each mandated name exactly; never a pattern for a closed set, never a decision for the user.
- [Locating a clause](locating-a-clause.md) — the Read tool alone, never `pypdf`; the contents pages at physical 11 to 27, then printed page plus one.
- [Oversized tool output](oversized-tool-output.md) — read large files in bounded windows; one huge result truncates everything after it.

## Tests

- [Every LRM rule has been swept for tests](every-lrm-rule-has-been-swept.md) — each case of IEEE 1800-2023 already has a test, plain if it passes and `DISABLED_` if not; start from those.
- [Searching for a test before adding one](searching-for-a-test-before-adding-one.md) — search all of `test/`, open what is found and trace its code; add only what it would not catch.
- [A deleted test leaves its cases shown](a-deleted-test-leaves-its-cases-shown.md) — establish what it asserts, what the standard requires and what still shows each correct case; the commit says so.
- [The standard test pyramid defines the tiers](the-standard-test-pyramid-defines-the-tiers.md) — unit, integration and end-to-end mean what the published pyramid says; another repository's notes are never the reference.
- [Test-driven development](test-driven-development.md) — tests first, each traced to fail for its issue's reason before the fix, CI showing it pass; a test lands in the same commit as its code, and no src line lands uncovered.
- [lrm-tests issues are tests only](lrm-tests-issues-are-tests-only.md) — an `lrm-tests` issue lands its tests alone, nothing under src/, failing ones under `DISABLED_`; every other issue lands fix and tests together.
- [Fixing a problem in full](fixing-a-problem-in-full.md) — list every case of the rule, each way its construct and type are written included, each on the issue of its problem, then test and fix every case the issue in hand lists in one push.
- [Inputs that discriminate](discriminating-test-inputs.md) — choose values where incorrect code gives a different answer from correct code.
- [Naming the report in a rejection test](naming-the-report-in-a-rejection-test.md) — use `ReportedError` with message, line and exact `Subclause("…")`.
- [Rename rather than delete a duplicate](renaming-rather-than-deleting-a-duplicate-test.md) — keep both files covering one rule and qualify the names.
- [A test that constrains a fix](a-test-that-constrains-a-fix.md) — a case failing only on a wrong fix is not redundant; name the wrong fix it catches before deleting it.
- [Letter suffixes on split test files](test-file-letter-suffixes.md) — every file in a split family ends with a letter; the bare name means one file.
- [A VpiDesignRun SetUp calls the base first](vpi-design-run-setup.md) — an override skipping `VpiDesignRun::SetUp()` builds no VPI model, and its cases read leftovers.
- [The VPI error status is read alone](vpi-error-status-is-read-alone.md) — read `vpi_chk_error` into a local right after the call it checks, never beside another VPI call.
- [Sweeping a citation change](sweeping-a-citation-change.md) — grep the whole tree for the message the diagnostic prints, not only the files named after the old subclause.
- [A braced case's closing brace is a line](braced-case-closing-brace-is-a-line.md) — `case X: { …; break; }` leaves a `}` llvm-cov counts and nothing runs; move the work into a helper.
- [Header templates are covered through the library](header-templates-are-covered-through-the-library.md) — drive one library caller through every branch; a test's own instantiation earns none.
- [A switch needs a reachable default](switch-needs-a-reachable-default.md) — make one real case the `default`, or llvm-cov counts the implicit one as missed.

## Verification

- [Verifying through CI](verifying-through-ci.md) — nothing is built or run locally, no build, unit test or probe; push and read CI's run.
- [A rule conforms only when tests show it](a-rule-conforms-only-when-tests-show-it.md) — only a test asserting the standard's outcome shows a case conforms; an untested case is filed.
- [Reading a CI run](reading-a-ci-run.md) — no push while a run is in progress or queued; `gh run view --log-failed` after.
- [Fetching a large job log](fetching-a-large-job-log.md) — when `gh` returns nothing for a job log, curl `actions/jobs/<id>/logs` with `gh auth token` and read it with `grep -a`.
- [gh run list --commit takes a full SHA](gh-run-list-commit-takes-a-full-sha.md) — pass `$(git rev-parse HEAD)`; a short SHA lists no run.
- [A push starts a run per workflow](a-push-starts-a-run-per-workflow.md) — one commit can start several runs and `--limit 1` picks one; watch every run the commit lists.
- [Watching a CI run](watching-a-ci-run.md) — `gh run watch <id> --interval 60 --exit-status` in the background; the default poll trips the secondary rate limit.
- [Long-running commands in the background](long-running-commands-in-the-background.md) — anything over about a minute, a CI watch included, runs with `run_in_background: true`.
- [Waiting while anything runs in the background](waiting-while-anything-runs-in-the-background.md) — a background command is its turn's last call; until its notification, wait, but file issues and do what the user instructs at any time, at once.
- [Fixing a red run after a push](fixing-a-red-run.md) — fix your push's red run, caused or inherited, in a push of its own first; red only on a coverage gate, `assert-coverage` or an `assert-coverage-<tier>-tests` job for unit, integration or e2e, holds nothing up.
- [Read the sv-tests log first](reading-the-sv-tests-log-first.md) — deltahdl's own output is already under every FAIL line.
- [sv-tests is a suite](sv-tests-is-a-suite-not-a-corpus.md) — write suite, revision, deltahdl and evaluate; never corpus, runner, score or the tool.

## Scripts and CI mechanisms

- [Failing loudly](failing-loudly-in-orchestrators.md) — an orchestrator under `scripts/` raises or exits non-zero; it never skips and carries on.
- [A reminder states one matter](a-reminder-states-one-matter.md) — each autopilot reminder holds one indivisible matter and fires every 15 minutes; two matters make two reminders.
- [A reminder is the delivery that never misses](a-reminder-is-the-delivery-that-never-misses.md) — never cut one for repeating a memory, which is read only when recalled; judge it over every table its form schedules.
- [CI shows all output](ci-shows-all-output.md) — every step prints all its tools say: no quiet flags, no /dev/null.
- [CI toolchain versions](ci-toolchain-versions.md) — LLVM's major is install-llvm's default, moved in its own commit; platform-named jobs pin their image; the rest floats; Actions tags stay at their major.
- [What an allowlist entry rests on](allowlist-entries-rest-on-a-reading.md) — a name joins a list under `etc/` only for the reason it admits, given in the commit that adds the line.
- [A need another need implies is left out](a-need-another-need-implies-is-left-out.md) — leave a job out of `needs` when another listed job already has it above, unless `needs.<job>.` is read, and drop a condition clause another clause already requires; ordering and `failure()` follow the chain.
- [Job names start with a verb](job-names-start-with-a-verb.md) — a new job's or composite action's name opens with the action its steps take, as in `summarize-commits`; a renamed job keeps its family's form.
- [Never weakening a gate](never-weakening-a-gate.md) — fix a red gate in the code: no lowered threshold, disabled check, exempted name or `continue-on-error`.
- [The test clang-tidy config mirrors the source one](clang-tidy-test-config-mirrors-src.md) — change `etc/clang_tidy/src.yml` and `test_src.yml` together.
- [Scans stand on their own](scans-stand-on-their-own.md) — no scanning job needs another or a path detector, except a scan needing its script's test job; each step reporting findings carries `if: ${{ !cancelled() }}`.
- [Script tests run only on untested code](script-tests-run-only-on-untested-code.md) — each script has a `test-<name>` job, skipped when its code already passed, needed by every job that runs the script; a new script gets a job, a row and two outputs in `determine-which-script-tests-to-run`.
- [A skipped job skips every default job below it](a-skipped-job-skips-every-default-job-below-it.md) — an `if:` without a status function is skipped by any skipped or failed ancestor; jobs below a test job carry `!cancelled() && !failure()`.
- [A workflow's paths name the programs its jobs run](workflow-paths-name-the-programs-its-jobs-run.md) — a tree whose program a job runs goes in the `paths` filter and the `assert-no-comments` trees.
- [The cache budget is two generations](cache-budget-is-two-generations.md) — twice what one run of every cached job stores has to fit in the 10 GB Actions cache.

## Issues

- [A finding joins the push or is filed](a-finding-joins-the-push-or-is-filed.md) — a finding under the push's subclause or through code it changes goes in that push, as its own issue when another problem; every other finding is filed.
- [Searching for an existing report before filing](searching-for-an-existing-report-before-filing.md) — grep all of src/ and test/ for the rule's own words before filing "not reported".
- [One indivisible problem per issue](one-indivisible-problem-per-issue.md) — one thing deltahdl gets wrong or leaves untested that one fix corrects, every case listed; a rule can hold several; split two, merge repeats; issues of one subclause or code path share a push.
- [Research lives in issues](research-lives-in-issues.md) — file a plan that outlives the session, and each finding, as it arises.
- [Issues carry a standard label and a clause label](issues-carry-a-standard-and-a-clause-label.md) — a standard's issue carries its standard's label and its `§N` or `Annex X`, as does a defect whose fix rewrites a rule's tests; a coverage or harness issue neither.
- [Issue sections take headings](issue-sections-take-headings.md) — open each section of an issue body with `## Heading`, never a bolded first sentence.
- [Guarding an issue body rewrite](guarding-an-issue-body-rewrite.md) — chain fetch, edit and `--body-file` with `&&` and a size check; recover an emptied body through GraphQL `userContentEdits`.
- [Issues define their terms](issues-define-their-terms.md) — write so a fresh session can act alone: say what each file, term and cited clause is and why it is there; no house layout.
- [Issues state the conclusion](issues-state-conclusions-not-the-trail.md) — a finding that settles a question replaces the options it ruled out.
- [A question the rules answer is not a decision](a-question-the-rules-answer-is-not-a-decision.md) — 'needs decision' only when the reminders, the issue, its links and both standards leave it open; read the whole memory first.
- [Comments from other accounts are ignored](comments-from-other-accounts-are-ignored.md) — only `jdrowne` counts on an issue; anyone else's comment gets no action or reply.

## Talking with the user

- [What the user instructs is done](what-the-user-instructs-is-done.md) — in full and at once; no memory, reminder, background command or CI run holds it back.
- [One point per message](one-point-per-message.md) — one point or one decision per message, in plain words; say what each named thing is and whether it exists or is proposed.

## The notes themselves

- [Recording what a session learns](recording-what-a-session-learns.md) — `.claude/memories/`, one flat directory, one indivisible fact per file, front matter, a line here, Markdown links `[name](name.md)` between files and never `[[name]]`, and no history: the reason, never when or after what.
