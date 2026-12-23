---
name: a-batch-waits-for-a-green-run
description: "The next batch of coverage gaps begins only after two things: a run in which every job but assert-coverage-unit-tests and assert-coverage-integration-tests passes, and every issue that should be closed is closed. Until the run is green only the other jobs' failures are fixed, with no gaps beside them; until the issues are settled the hooks refuse every edit, commit and push that changes deltahdl. While a push's runs are watched only its push is held."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-23T12:53:56.099Z
  originSessionId: 48475089-ec3d-4e38-9eef-aae042bfda48
---

# A batch waits for a green run

A run is green when every job passes, with two exceptions: `assert-coverage-unit-tests` and `assert-coverage-integration-tests`, whose gaps are what the batches close. `assert-coverage-e2e-tests` is no exception, so a gap it reports has to be closed first, like a failed test. Two things come before each batch of gaps ([[coverage-gaps-are-closed-in-batches]]):

1. **The last run is green.** While another job fails, the failures of those other jobs are the only work. Their fixes go out in a push of their own, held to no minimum of gaps, and every commit in it that changes deltahdl names one of them.
2. **Every issue that should be closed is.** Each open issue named by a commit pushed since the issues were last settled is looked at against the green run. One whose own problem is shown solved is closed ([[closing-an-issue-once-its-run-is-clean]]). One with a case left gets a section `## What keeps it open` in its body, naming the last commit that names the issue and saying which cases are left and what each needs. An issue labelled `needs decision`, or with a label autopilot skips, is left as it is. So is one the run itself shows unsolved: it names a test still `DISABLED_` at the run's commit, or it carries a coverage gate's label and names a function the run still lists a gap of.

**Why:** On 2026-12-23 the user asked for both. None of the nine runs finished since the last green one, of bf7434407 on 2026-12-22, had passed every other job, while further batches went out with the fixes, and because the unit gate did not run in the latest of them the gaps those batches named stayed unmeasured. In the same time 186 open issues had been named by pushed commits and none closed.

**How to apply:**

- `.claude/hooks/red_runs.py` decides both from `judge_run.json`. A failure outside the two gates makes `guard_bash.py` refuse a commit that names none of those failures, and a push holding such a commit. With none left, `guard_edit.py` and `guard_bash.py` refuse every edit, shell write, commit and push under `src/`, `test/src/` or `lib/cpp/` until the verdict is of the commit `origin/main` is at and `.claude/hooks/finished_issues.py` finds every issue settled.
- While `judge_run.py` watches a push neither check holds an edit or a commit, since the user asked on 2026-12-23 that nothing but a push be blocked then ([[only-a-push-waits-while-ci-runs]]). A batch may so be begun before the verdict, and its push meets both checks once the verdict is in.
- `finished_issues.py` asks GitHub about the issues the commits name with `Refs #N`, and refuses when GitHub does not answer. Once all are settled it writes the commit to `issues_settled` in the repository's `.git` folder and counts from there the next time. Without that file it counts from bf7434407. Issues named only by older commits are not looked at.
- For each issue still to be settled `finished_issues.py` looks up the tests and functions its body names, in the files under `test/src/` at the pushed commit and in the verdict's gaps. It leaves out the issues the run shows unsolved, lists the rest, and names first those with nothing shown against them. The user agreed to these lookups on 2026-12-23; on that day they cut 186 issues to 84, 20 of them to be taken first. They never show an issue solved, since a test's name does not say which cases it shows: open each test before closing. A body that only mentions another issue's disabled test is left out as well, so name such a test by its issue instead.
- A commit made for a batch before the run turned out red stays behind: put the fixes first and push the last of them as `<commit>:main`.
- A failure that waits on an issue autopilot was told to skip holds nothing here either ([[a-failed-run-is-the-only-work]]).
- Write `## What keeps it open` from what the run shows, never to get past the hook: it cannot tell a true section from an empty one.
