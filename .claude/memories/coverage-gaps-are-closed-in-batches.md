---
name: coverage-gaps-are-closed-in-batches
description: "Coverage gaps are taken in batches of 500 or more, or every gap left when fewer are: any of them, from anywhere in the list, picked because they go together, traced together and sent out in one push. The number is worked towards and refuses nothing: a push with fewer goes out when there is a reason, and the user is told it."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-31T14:08:39.000Z
---

# Coverage gaps are closed in batches

Work on the gaps of `assert-coverage-unit-tests` and `assert-coverage-integration-tests` aims at 500 or more of them a push, or at all that are left when fewer are. That is an aim and not a limit: when there is a reason to send out fewer, such as finished fixes of something else, the push goes out and the user is told the reason. None goes out until a run passes every other job, `assert-coverage-e2e-tests` included, and every issue that should be closed is; one may be written and committed before that. A gap is one line or one side of one condition, as a gate reports it, so a function can hold several.

**Why:** On 2026-12-21 the user set a minimum of 50, when that day's pushes had named between one and six failures each while the two gates listed 128 gaps under 87 names. On 2026-12-22 the user raised it to 100, and later that day to 1000. On 2026-12-23 it kept 16 finished bug fixes from going out, and the user made it something to work towards. On 2026-12-31 the user lowered it to 500, while a batch of more than 1000 still waited for its push. A run can take an hour, and nothing is done while it goes on ([[nothing-is-done-while-deltahdl-yml-runs]]).

**How to apply:**

- Any 500 will do. The user made plain on 2026-12-21 that the number is a count, not the top of the list: neither the order of the gate's log nor the issue list's decides which gaps are taken. Pick ones that go together, sharing a function, a source file or a test file, and know the whole batch before tracing any of it.
- The log of each gate's job lists every gap, whichever push left it, so the batch always comes from the log of the last run ([[fetching-a-large-job-log]]). No hook compares it with the lines of a push, as the user agreed on 2026-12-29: a gap a push adds shows up when the list is worked down. An open `assert-coverage-unit-tests` issue that holds a gap taken joins the push with `Refs #N`: a batch is the one kind of push that may hold several issues ([[one-indivisible-problem-per-issue]]). A commit that closes no gap names none.
- A function's name counts every gap listed under it, so a commit names a function only when it leaves none of them open.
- A failed test, build or lint job is no gap, and neither is a gap of the e2e gate: it is fixed before the batch, in a push without one.
- The number never excuses a weaker fix: each gap still gets its clauses, its trace and its own test or removal ([[never-weakening-a-gate]]).
