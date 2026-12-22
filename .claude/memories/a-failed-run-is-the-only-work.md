---
name: a-failed-run-is-the-only-work
description: "While the last verdict of judge_run.py lists failures, the sole job is to fix the code so that CI passes: no other issue, draft, finding or started task is worked until a verdict lists none, though a finding met meanwhile is still filed as an issue the moment it is found. Nothing is exempt: every failure of the run counts, every gap of all three coverage gates included."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-21T19:30:00.000Z
  originSessionId: e05c36b9-2451-416e-b6c2-c82e365a04e6
---

# A failed run is the only work

When a verdict lists failures, fixing the code until CI passes is the one thing the session works on. Every issue, draft and task that fixes none of those failures waits, however far along it is. So does the fix of a finding met on the way, but not its filing: the finding is filed as an issue the moment it is found, as every finding is ([[a-finding-goes-in-the-first-push-that-can-take-it]]), and only its fix waits, unless that fix is also the fix of a listed failure. What the user asks for directly is still done.

No failure is exempt. `judge_run.py` writes every one to `stops` in `judge_run.json`, whichever push it was first charged to: every gap and error of `assert-coverage-unit-tests`, `assert-coverage-integration-tests` and `assert-coverage-e2e-tests`, however old the line, the dead-code jobs, a job that failed in each of main's last five runs, and a failure that waits on a decision in an open issue. When a push's runs did not measure a coverage gate, its gaps are taken from the last run on `main` that did, and when no run did, the judge's output says so.

**Why:** On 2026-12-21 the user asked that every failure hold pushes, with no kind left out. On 2026-12-20 the user asked that a failed run be the only work. Until then a red run needed only one of its failures fixed in the next push, the rest of the work went on beside it, and `main` stayed red from push to push. Later the same day the user corrected one part of it: findings had been piling up in `push_state.md` unfiled across red run after red run, and the user wants a problem on the tracker as soon as it is known, with no wait on CI.

**How to apply:**

- Trace each listed failure to the code that causes it and fix it there, with the clauses, tests and issue that fix needs, and never by weakening a test or a gate ([[never-weakening-a-gate]]).
- Put every fix the push can take into one push, name each failure in the commit that fixes it, written as the verdict writes it, push, and judge the run ([[nothing-is-done-while-ci-runs]]). A list too long for one push goes out in parts, each closing at least 50 of the coverage gaps listed, or all that are left ([[coverage-gaps-are-closed-fifty-at-a-time]]).
- `guard_bash.py` refuses a commit or a push that changes `src/`, `test/src/` or `lib/cpp/` and names none of them. The push check asks for one failure of any kind and at least 50 of the coverage gaps, never for the whole list unless it is shorter ([[work-is-pushed-after-each-verdict]]). While autopilot is on, its Stop hook gives this job in place of the issue list, and a compaction restates it first.
- A finding met while fixing them is searched for among the open issues and filed at once, or added to the open issue that holds it; `push_state.md` records its issue number, never an unfiled finding.
- Once a verdict lists nothing, close what CI has shown solved and go on with the started work, the issues filed during the red runs included ([[started-work-goes-out-before-new-work]]).
