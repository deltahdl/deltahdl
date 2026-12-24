---
name: coverage-gaps-are-closed-in-batches
description: "Coverage gaps are taken in batches of 1000 or more, or every gap left when fewer are: any of them, from anywhere in the list, picked because they go together, traced together and sent out in one push. The number is worked towards and refuses nothing: a push with fewer goes out when there is a reason, and the user is told it."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-23T03:57:25.000Z
---

# Coverage gaps are closed in batches

Work on the gaps of `assert-coverage-unit-tests` and `assert-coverage-integration-tests` aims at 1000 or more of them a push, or at all that are left when fewer are. That is an aim and not a limit: when there is a reason to send out fewer, such as finished fixes of something else, the push goes out and the user is told the reason. None goes out until a run passes every other job, `assert-coverage-e2e-tests` included, and every issue that should be closed is ([[a-batch-waits-for-a-green-run]]); while a push's runs are watched, one may be written and committed ([[only-a-push-waits-while-ci-runs]]). A gap is one line or one side of one condition, as a gate reports it, so a function can hold several.

**Why:** On 2026-12-21 the user set a minimum of 50, when that day's pushes had named between one and six failures each while the verdict listed 128 gaps under 87 names. On 2026-12-22 the user raised it to 100, and later that day to 1000. On 2026-12-23 it kept 16 finished bug fixes from going out, and the user made it something to work towards. A run can take an hour, and no other push goes out while it does ([[only-a-push-waits-while-ci-runs]]).

**How to apply:**

- Any 1000 will do. The user made plain on 2026-12-21 that the number is a count, not the top of the list: neither the verdict's order nor the issue list's decides which gaps are taken. Pick ones that go together, sharing a function, a source file or a test file, and know the whole batch before tracing any of it.
- The verdict lists every gap the two gates last reported, whichever push left it, so the batch always comes from its list, `stops` in `judge_run.json` ([[a-failed-job-is-fixed-first]]). An open `assert-coverage-unit-tests` issue that holds a gap taken joins the push with `Refs #N`. `.claude/hooks/red_runs.py` counts the listed gaps whose function the push's commits name, and `guard_bash.py` says at the push how many that is when it is short of the aim. A gap that waits on an issue autopilot was told to skip is left out of both counts. The number is `GAP_AIM` in `.claude/hooks/rules.py`. A commit that closes no gap names none.
- A function's name counts every gap listed under it, so a commit names a function only when it leaves none of them open.
- A failed test, build or lint job is no gap, and neither is a gap of the e2e gate: it is fixed before the batch, in a push without one.
- The number never excuses a weaker fix: each gap still gets its clauses, its trace and its own test or removal ([[every-change-is-held-against-the-lrm]], [[never-weakening-a-gate]]).
