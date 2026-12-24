---
name: only-a-push-waits-while-ci-runs
description: "While CI runs the hooks refuse two kinds of push and nothing else: one that would cancel a run that has not ended, and one that changes deltahdl before the last verdict is in. A push of hooks, memories or scripts goes out while only deltahdl's run is left. Reading, tracing, edits, scripts, commits and issues all go on, each under its own rules, and the check that reads the last verdict holds no edit until the new one is in. The whole run is judged; there is no early verdict."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-23T00:00:00.000Z
---

# Only a push waits while CI runs

After a push, the hook `.claude/hooks/watch_push.py` starts `judge_run.py` and one watch for each workflow, which wakes the session as soon as a job of its run fails, and the work goes on beside them: tracing and writing fixes, edits anywhere in the repository, scripts, commits and issues. Two kinds of push wait. One that would start a workflow whose run has not ended waits for that run, because GitHub cancels it when the workflow starts again. One that changes deltahdl waits for the verdict. Any other push goes out at once. An issue whose proof is the run being watched is closed only on that verdict; one that an earlier green run already proves is not held.

**Why:** On 2026-12-20 the user had everything stop during a run, after a session had spent run after run tracing issues and writing drafts. On 2026-12-23 they let issues be worked during every run, then asked for `sed`, and then settled it whole: nothing but a push is to be blocked while CI runs. Later that day they pointed out that finished hook work was being held by deltahdl's run, which it had nothing to do with and could not cancel, and had a push wait only for the runs it would affect. An hour of each run had been lost, and the list of allowed commands had twice stopped work they had asked for.

**How to apply:**

- Bring `<scratchpad>/push_state.md` up to date before the push, and go on with the next work after it. No watch is started by hand.
- `judge_run.py` holds a lock on `judge_run.lock` in the repository's `.git` folder for as long as it watches. While it is held, `.claude/hooks/red_runs.py` refuses a push whose commits change `src/`, `test/src/` or `lib/cpp/`. Whoever holds the lock, `.claude/hooks/push_runs.py` works out from the path filters in `.github/workflows/` which workflows a push would start, asks GitHub for the unfinished runs on `main`, and refuses the push when one is of such a workflow, or when GitHub does not answer. Neither holds an edit for the last verdict: a batch of coverage gaps can be written before the issues are settled. Every check that has nothing to do with a run stays, such as the clauses a change to deltahdl declares ([[every-change-is-held-against-the-lrm]]).
- A job that has failed is work of its own at once, before the verdict, and comes before the tasks and autopilot ([[work-has-a-fixed-order]]).
- The verdict decides what the next push holds ([[work-is-pushed-after-each-verdict]]). When it lists a failure of a job other than the unit and integration coverage gates, the fixes of such failures go out first, and each commit made during the run that names none of them waits behind them. A batch's push still needs a green run and settled issues ([[a-batch-waits-for-a-green-run]]).
- The lock goes with the process, so a watcher that died opens the push again with no verdict in: start it again at once.
- The judge waits for every run of the push to end before it says anything final, so there is no early red verdict. Its notification arrives by itself; never sleep or poll for it.
