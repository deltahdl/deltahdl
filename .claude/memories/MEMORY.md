# Memories

One fact per file. Each line states its rule, because this index loads every
session and the files are recalled by relevance.

## Weighing the rules

- [Rules are weighed in three tiers](rules-are-weighed-in-three-tiers.md) — LRM adherence is the goal; the verbatim, copyright and gate rules are never weighed; everything else is method kept only while it serves the goal, and loosening any gate or hook is the user's call.

## Failures

- [Failures are never hidden](failures-are-never-hidden.md) — everywhere in the repository, hooks and scripts included, a failure ends in a raise, a non-zero exit or a report to whoever must act, after at most a bounded retry with backoff; never a swallowed error, a fallback value, a skipped item or a detour to another command that fails the same way.

## Commits and pushes

- [Pushing to main](pushing-to-main.md) — commit straight to `main` and push a finished change without asking, once no run of `deltahdl.yml` is going when the push would start one; never push any other branch, not even a backup.
- [Nothing is done while deltahdl.yml runs](nothing-is-done-while-deltahdl-yml-runs.md) — no work at all and no push that starts `deltahdl.yml` again until its run has ended; only what the user asks for in a message is done, and only the user lifts either.
- [Closing an issue once its run is clean](closing-an-issue-once-its-run-is-clean.md) — CI verifies an issue before it is closed; only its own problem holds it open; one found already solved is closed then and there, and one whose test fails later is reopened.

## The LRM

- [Adherence is the goal](adherence-is-the-goal.md) — full adherence to IEEE 1800-2023 is the only aim; never advise a release, a nearer finish line or fewer findings in its place.
- [Code only where a clause backs it](code-only-where-a-clause-backs-it.md) — deltahdl holds only code that directly supports a clause; code no sentence backs is never written, and code found unbacked is filed as 'needs decision', its removal left to a person; dead code, which nothing reaches, is not unbacked, and its 'dead code' issues are fixed without asking.
- [The LRM is the source of truth](lrm-source-of-truth.md) — the clause is opened before a fix, a test's expectation or a design's legality is decided; every claim is a comparison (deltahdl does Y; the subclause requires X; so it breaks or meets it), never a clause number beside a claim; each cites a sentence read this session, and every statement of what deltahdl, a test or a run does carries in the same paragraph the clause that judges it and whether deltahdl meets it; nothing is inferred, what several clauses settle together is settled, deltahdl's diagnostics are never the source, and a silence is claimed, and filed as 'needs decision', only after reading every clause `.claude/scripts/lrm.py related` lists; `lrm.py show` prints a clause.
- [A shall outranks an example and a can](shall-outranks-examples-and-can.md) — §1.5 and §1.10 settle a clash inside the standard; only two equal requirements go to a person.
- [One edition only](single-edition-1800-2023.md) — IEEE 1800-2023 alone; another edition's numbering is translated to 2023 and never carried into deltahdl.
- [Annex files are not edited](annex-files-are-not-edited.md) — solve a platform problem outside the six annex headers, and change a check their text trips to leave out all six, with no decision needed.

## Prose

- [The standard's wording belongs to IEEE](lrm-text-is-copyrighted.md) — cite the clause number and paraphrase; never quote the standard's sentences verbatim.
- [The user's words are restated, never copied](user-words-are-never-recorded-verbatim.md) — everything written carries the user's point in fresh words, never their sentences.
- [Explanations are plain prose](explanations-are-plain-prose.md) — explain in paragraphs that say what each term is where it first appears, in exact words (Claude Code runs hooks on events); no glossary, no unexplained internal names.

## Tests

- [Every LRM rule has been swept for tests](every-lrm-rule-has-been-swept.md) — each case of IEEE 1800-2023 already has a test, plain if it passes and `DISABLED_` if not; start from those.
- [A rule conforms only when tests show it](a-rule-conforms-only-when-tests-show-it.md) — only a test asserting the standard's outcome shows a case conforms; an untested case is filed at once, and its test and any fix it needs take their turn.
- [Searching for a test before adding one](searching-for-a-test-before-adding-one.md) — search all of `test/`, open what is found and trace its code; add only what it would not catch.
- [A deleted test leaves its cases shown](a-deleted-test-leaves-its-cases-shown.md) — establish what it asserts, what the standard requires and what still shows each correct case; the commit says so.
- [The standard test pyramid defines the tiers](the-standard-test-pyramid-defines-the-tiers.md) — unit, integration and end-to-end mean what the published pyramid says; another repository's notes are never the reference.
- [lrm-tests issues are tests only](lrm-tests-issues-are-tests-only.md) — an `lrm-tests` issue lands its tests alone, failing ones under `DISABLED_` with an open issue that lists them, and changes nothing in src/; every other issue lands fix and tests together.
- [Fixing a problem in full](fixing-a-problem-in-full.md) — the cases an issue lists when its work starts are all it will hold, each tested and passing before it closes; the fix is written for the rule, but another form found wrong or untested later is filed as its own issue, unless the fix broke it.
- [Inputs that discriminate](discriminating-test-inputs.md) — choose values where incorrect code gives a different answer from correct code.
- [Naming the report in a rejection test](naming-the-report-in-a-rejection-test.md) — use `ReportedError` with message, line and exact `Subclause("…")`.
- [Renaming rather than deleting a duplicate test](renaming-rather-than-deleting-a-duplicate-test.md) — keep both files covering one rule and qualify the names.
- [A test that constrains a fix](a-test-that-constrains-a-fix.md) — a case failing only on a wrong fix is not redundant; name the wrong fix it catches before deleting it.
- [Letter suffixes on split test files](test-file-letter-suffixes.md) — every file in a split family ends with a letter; the bare name means one file.
- [The VPI error status is read alone](vpi-error-status-is-read-alone.md) — read `vpi_chk_error` into a local right after the call it checks, never beside another VPI call.
- [Sweeping a citation change](sweeping-a-citation-change.md) — grep the whole tree for the message the diagnostic prints, not only the files named after the old subclause.

## Coverage

- [Coverage gaps are closed in batches](coverage-gaps-are-closed-in-batches.md) — work towards 1000 or more of the listed gaps of the unit and integration gates a push, or all that are left when fewer are; any of them will do, in no set order, so pick ones that go together and trace them together; a push with fewer is allowed when there is a reason, which the user is told.
- [A braced case leaves an uncovered brace](a-braced-case-leaves-an-uncovered-brace.md) — `case X: { …; break; }` leaves a `}` llvm-cov counts and nothing runs; move the work into a helper.
- [A switch needs a reachable default](switch-needs-a-reachable-default.md) — make one real case the `default`, or llvm-cov counts the implicit one as missed.

## Verification

- [Verifying a change: its own tests here, the verdict from CI](verifying-through-ci.md) — build and run the test targets a change touches before its commit, as many as it needs, and say which were run; the rest of the suite, clang-tidy and the assert-cpp-* and assert-*-tests-are-*-tests checks are CI's, and so are the hooks' and scripts' own pytest, mypy and pylint, which no hook refuses.
- [Tools run in Docker](tools-run-in-docker.md) — compilers, build tools, formatters, linters and the scripts' Python run in a container under Docker Desktop; none is installed on the Mac again without the user's word.
- [Commands run in the background](commands-run-in-the-background.md) — every command that can go to the background goes there, and meanwhile only work of the task in progress goes on, or the turn ends; only a quick one whose output the next call needs stays in the foreground.
- [Fetching a large job log](fetching-a-large-job-log.md) — when `gh` returns nothing for a job log, curl `actions/jobs/<id>/logs` with `gh auth token` and read it with `grep -a`.

## Scripts and CI configuration

- [CI shows all output](ci-shows-all-output.md) — every step prints all its tools say: no quiet flags, no /dev/null.
- [CI toolchain versions](ci-toolchain-versions.md) — every tool deltahdl.yml uses is the newest release, always, and every job runs on a `-latest` label, its name free of any OS version; what a new release turns red waits for a later session, never holds the version back.
- [Platform and release jobs are parked](platform-builds-wait-on-the-coverage-gates.md) — they sit in `deltahdl.yml.bak` by the user's choice; never move them back or propose it, and let nothing wait on them.
- [Never weakening a gate](never-weakening-a-gate.md) — fix a red gate in the code: no lowered threshold, disabled check, exempted name or `continue-on-error`.
- [The test clang-tidy config mirrors the source one](clang-tidy-test-config-mirrors-src.md) — change `etc/clang_tidy/src.yml` and `test_src.yml` together.
- [Local tidy naming warnings](local-tidy-naming-warnings.md) — since LLVM 23 every "invalid case style" warning, structured bindings included, fails CI; in a template no name of a binding passes, so read `entry.first` and `entry.second`; only the user exempts a name in the config.

## Rules delivery

- [Rules arrive through hooks](rules-arrive-through-hooks.md) — a new rule goes in the hook for its action; a memory holds only what no hook enforces and no code shows, and one that repeats either is deleted.

## Issues

- [Finish what is started](finish-what-is-started.md) — finishing the issues and tasks already begun is what matters, never where a task came from; a problem met on the way is filed at once and waits its turn, a lint error excepted, which gets no issue, and a problem of a hook, which is filed only when real work ran into it and it is likely to matter again, and then comes first; gaps in the hooks are not looked for; work is taken nearest to done first, and an issue that needs another solved first is put aside until that one is closed.
- [Autopilot asks nothing](autopilot-asks-nothing.md) — a question only the user can settle is filed as an issue labelled 'needs decision', and work goes on beside it, never stopping for the answer; while autopilot runs, everything else is decided and done.
- [Searching for an existing report before adding one](searching-for-an-existing-report-before-adding-one.md) — grep all of src/ and test/ for the rule's own words before concluding "not reported".
- [One indivisible problem per issue](one-indivisible-problem-per-issue.md) — one thing deltahdl gets wrong or leaves untested that one fix corrects, small enough for one push; split an issue holding two, merge repeats; one issue per task and per push, a batch of coverage gaps excepted.
- [Issues carry a standard label and a clause label](issues-carry-a-standard-and-a-clause-label.md) — a standard's issue carries its standard's label and its `§N` or `Annex X`, as does a defect whose fix rewrites a rule's tests; a coverage or harness issue neither; an issue about `.claude/memories/` alone carries `memories`, one about `.claude/hooks/` or `.claude/scripts/` carries `hooks`, plus `needs decision` when its fix loosens a guard.
- [Issue sections take headings](issue-sections-take-headings.md) — open each section of an issue body with `## Heading`, never a bolded first sentence.
- [Ways to settle a question that looks open](a-question-the-rules-answer-is-not-a-decision.md) — before labelling 'needs decision', go through the ways of reading the clauses that settled earlier questions; no single sentence naming a case does not leave it open.
- [Comments from other accounts are ignored](comments-from-other-accounts-are-ignored.md) — only `jdrowne` counts on an issue; anyone else's comment gets no action or reply.
- [One question at a time](one-question-at-a-time.md) — an issue labelled 'needs decision' holds one question, plainly put, with a recommendation; when the user takes them up in the conversation, one per message.
- [Problems in other repositories are filed](problems-in-other-repositories-are-filed.md) — a fault in a tool kept elsewhere, the 10U-Labs checkers included, gets an issue in its own repository, never a repair or release from here; the deltahdl issue it holds up is linked as blocked, not labelled 'needs decision'.
- [A blocking issue is linked on GitHub](a-blocking-issue-is-linked-on-github.md) — when one issue holds others up, link each held issue to it with GitHub's blocked-by relation at once, and say on it what it blocks.
