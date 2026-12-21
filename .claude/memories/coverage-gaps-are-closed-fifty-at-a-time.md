---
name: coverage-gaps-are-closed-fifty-at-a-time
description: "Unit coverage gaps are taken in batches of 50 or more, or every gap left when fewer are: any of them, from anywhere in the list, picked because they go together, traced together and sent out in one push. guard_bash.py refuses a push that names fewer of the gaps the last verdict lists."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-21T19:30:00.000Z
---

# Coverage gaps are closed fifty at a time

A push that closes gaps `assert-coverage-unit-tests` reports closes at least 50 of them. When fewer than 50 are left, it closes them all. A gap is one line or one side of one condition, as the gate reports it, so a function can hold several.

**Why:** On 2026-12-21 the user set this minimum. A run takes up to about 45 minutes and nothing else is done while it goes on ([[nothing-is-done-while-ci-runs]]), and the pushes of that day named between one and six failures each while the verdict listed 128 gaps under 87 names.

**How to apply:**

- Any 50 will do. The user made plain the same day that the minimum is a count, not the top of the list: neither the verdict's order nor the issue list's decides which gaps are taken. Pick ones that go together, sharing a function, a source file or a test file, and know the whole batch before tracing any of it.
- While the last verdict lists failures, the batch comes from the gaps it lists ([[a-failed-run-is-the-only-work]]). `.claude/hooks/red_runs.py` counts the listed gaps whose function the push's commits name, and `guard_bash.py` refuses a push to `main` that changes `src/`, `test/src/` or `lib/cpp/` and names fewer than 50, or fewer than all when under 50 are listed. The number is `LEAST_GAPS` in `.claude/hooks/rules.py`. A commit still needs to name only one failure.
- A function's name counts every gap listed under it, so a commit names a function only when it leaves none of them open.
- A failed test, build or lint job is no gap: it is fixed in the same push and does not count toward the 50.
- Once no failure is listed, the batch comes from the open `assert-coverage-unit-tests` issues, as many of them as 50 gaps take. No hook counts these, since `judge_run.json` leaves the older gaps out, so the loop text and the commit rules state the minimum.
- The minimum never excuses a weaker fix: each gap still gets its clauses, its trace and its own test or removal ([[every-change-is-held-against-the-lrm]], [[never-weakening-a-gate]]).
