---
name: a-failed-job-is-fixed-first
description: "When the last verdict of judge_run.py lists a failure of any job but the unit and integration coverage gates, fixing it comes before the task list and autopilot, and a hook refuses other work on deltahdl until the fix is pushed. The gaps of the integration gate come next, and those of the unit gate last, after the tasks."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-23T00:00:00.000Z
  originSessionId: 48475089-ec3d-4e38-9eef-aae042bfda48
---

# A failed job is fixed first

A failure of any job other than `assert-coverage-unit-tests` and `assert-coverage-integration-tests` is fixed before other work on deltahdl goes on, and `.claude/hooks/priorities.py` refuses that other work until the fix is pushed ([[work-has-a-fixed-order]]). The gaps of the integration gate count there as failures too. Those of the unit gate are different. There are thousands of them, they are closed batch by batch ([[coverage-gaps-are-closed-in-batches]]), and they come last, after the tasks in the task list. A commit that changes deltahdl names what it is for: a listed failure, or while none is left an issue of an open task. A finding is filed as an issue the moment it is found, whatever the last run says ([[a-finding-goes-in-the-first-push-that-can-take-it]]).

`judge_run.py` writes every failure to `stops` in `judge_run.json`, whichever push it was first charged to: every gap and error of the unit, integration and e2e coverage gates, however old the line, the dead-code jobs, and a job that failed in each of main's last five runs. When a push's runs did not measure a coverage gate, its gaps are taken from the last run on `main` that did, and when no run did, the judge's output says so.

A failure may wait on a person. An open issue lists it in a section `## Failures that wait on it`, as a list item that begins with its name in backticks, written as the verdict writes it, and `judge_run.py` records the issue's labels beside the failure, under `waits`. While autopilot runs with `--skip-label` for one of those labels, that failure holds no push. Without autopilot, or without that flag, it holds them like the rest. A name that merely stands elsewhere in an issue's text exempts nothing.

**Why:** On 2026-12-20 the user asked that a failed run be the only work, after `main` had stayed red from push to push. A commit check was added for it, and it counted coverage gaps as failures. On 2026-12-23 it refused 15 of 16 finished bug fixes, which the user had themself put before the next batch of gaps, because none of them closed a gap. The user had the check taken out whole: they don't expect more than five thousand gaps to be closed at once, and want other problems fixed whenever that suits. Later that day, after the session had read code for another bug while two lint jobs were red, they asked for hooks that hold it to the failures, and set the order of all work.

**How to apply:**

- Trace each failure to the code that causes it and fix it there, with the clauses, tests and issue that fix needs, and never by weakening a test or a gate ([[never-weakening-a-gate]]).
- The commit that fixes a listed failure names it, written as the verdict writes it. A commit that does a task names the task's issue.
- What the push check in `.claude/hooks/red_runs.py` asks for is in [[work-is-pushed-after-each-verdict]].
- List a failure under an issue's `## Failures that wait on it` only when nothing but the decision can mend it. A function's name covers every gap under it, so it goes there once every other gap of the function is closed. The verdict records it, so run `judge_run.py` again on the pushed commit after adding one. Name in autopilot's closing report every failure still waiting: CI stays red for it.
