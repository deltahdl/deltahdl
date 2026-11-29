---
name: a-need-another-need-implies-is-left-out
description: "A job in deltahdl.yml lists a job in needs only when no other job it lists already has that job above it, unless its if or steps read needs.<that job>, and drops a condition clause another clause already requires; ordering and status functions already follow the chain."
metadata:
  node_type: memory
  type: feedback
  originSessionId: b75328b7-93de-41bd-ab1e-55bac3ae377b
  modified: 2026-11-29T17:24:15.302Z
---

# A need another need implies is left out

A job's `needs:` in `.github/workflows/deltahdl.yml` lists a job only when no other job in that same list already has it as an ancestor. There is one exception: a job whose condition, steps or env read `needs.<that job>.result` or `needs.<that job>.outputs` lists it however far up it sits, because GitHub exposes only direct needs through the `needs` context.

**Why:** The user asked for the graph to carry no gate that a chain of needs already gives. A job starts only after every job above it has finished, since each job in the chain waits on its own needs. `failure()` and the implicit `success()` look at every ancestor, as [a-skipped-job-skips-every-default-job-below-it](a-skipped-job-skips-every-default-job-below-it.md) has it. So a second path to an ancestor changes neither when the job starts nor what stops it.

**How to apply:**

- Before adding a job to `needs`, check whether another job already listed reaches it. If one does and nothing reads `needs.<job>.`, leave it out.
- Before removing a job from the list that something else in the graph used to reach, check every job below for an entry this one made redundant. Those entries are now needed again.
- To check a change, compare every job's set of ancestors before and after. A removal that leaves every set the same changes neither ordering nor gating.
- A condition clause is left out on the same grounds when another clause of the same condition already requires it. That clause could be `needs.X.result == 'success'`, or a test job's success-or-passed pair. Once nothing else reads `needs.X.`, X leaves the list too. The ancestor comparison cannot show this, so check each job between the two. A job under `!cancelled() && !failure()` that succeeded saw no failed ancestor, and a job that downloads an artifact by `name:` fails when the job that uploads it did not run. That is how `needs.unit-test-<variant>.result == 'success'` in `run-sv-tests-<variant>` already requires `cache-sv-tests` and `test-run-sv-tests` to have done their part: the build above `unit-test-<variant>` waits for `assert-coverage`, which downloads the profiles only `sv-tests-coverage` uploads, and that job runs only when those two have done theirs.
- A clause stays when the job it names has a condition that lets failures through, so its success says nothing about the jobs above it. Examples are `cache-sv-tests` and the coverage jobs, which do not check the trace jobs they wait for.
- A rule that a job "needs" another, such as a script's job needing the script's test job in [script-tests-run-only-on-untested-code](script-tests-run-only-on-untested-code.md), holds when the other job is anywhere above it.
