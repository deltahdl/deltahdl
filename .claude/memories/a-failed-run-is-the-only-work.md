---
name: a-failed-run-is-the-only-work
description: "While the last verdict of judge_run.py lists failures, the sole job is to fix the code so that CI passes: no other issue, draft, finding or started task is worked until a verdict lists none. Exempt are the integration and e2e coverage gates' errors, the unit gate's older gaps and what an open 'needs decision' issue names."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-20T10:40:00.102Z
  originSessionId: e05c36b9-2451-416e-b6c2-c82e365a04e6
---

# A failed run is the only work

When a verdict lists failures, fixing the code until CI passes is the one thing the session works on. Every issue, draft and task that fixes none of those failures waits, however far along it is. So does a finding met on the way: it is written in `<scratchpad>/push_state.md` and filed once CI passes. What the user asks for directly is still done.

Some failures are exempt, and `judge_run.py` leaves them out of the list it writes to `stops` in `judge_run.json`:

- the errors of `assert-coverage-integration-tests` and `assert-coverage-e2e-tests`;
- the unit gate's gaps on lines no push since its last measurement added, which the open `assert-coverage-unit-tests` issues hold;
- a failure an open issue labelled `needs decision` names, since no code mends it until the user decides.

Everything else counts, whichever push it was first charged to: the dead-code jobs, and a job that failed in each of main's last five runs, included.

**Why:** On 2026-12-20 the user asked for this. Until then a red run needed only one of its failures fixed in the next push, the rest of the work went on beside it, and `main` stayed red from push to push.

**How to apply:**

- Trace each listed failure to the code that causes it and fix it there, with the clauses, tests and issue that fix needs, and never by weakening a test or a gate ([[never-weakening-a-gate]]).
- Put every fix the push can take into one push, name each failure in the commit that fixes it, written as the verdict writes it, push, and judge the run ([[nothing-is-done-while-ci-runs]]). A list too long for one push goes out in parts.
- `guard_bash.py` refuses a commit or a push that changes `src/`, `test/src/` or `lib/cpp/` and names none of them. The push check still asks for one rather than all ([[work-is-pushed-after-each-verdict]]). While autopilot is on, its Stop hook gives this job in place of the issue list, and a compaction restates it first.
- Once a verdict lists nothing, close what CI has shown solved, file what was written down, and go on with the started work ([[started-work-goes-out-before-new-work]]).
