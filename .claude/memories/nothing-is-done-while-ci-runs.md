---
name: nothing-is-done-while-ci-runs
description: "From the moment a push's runs are watched until judge_run.py gives its verdict, the session does nothing at all: no reading, tracing, drafting, filing, committing or upkeep. Only what the user asks for in a message sent during the run is done. The whole run is judged; there is no early verdict."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-22T23:44:04.000Z
---

# Nothing is done while CI runs

After a push, starting `judge_run.py` in the background is the last call of the turn, and the turn ends there. Until the verdict arrives nothing is worked on, read-only work included: no tracing of the next issue, no drafts, no filing, no commits, no task list or memory upkeep, and no look at the watcher's output. The one thing done during a run is what the user asks for in a message sent while it goes on, and nothing beyond it.

**Why:** On 2026-12-20 the user asked for this, after a session had spent run after run tracing issues and writing drafts.

**How to apply:**

- Write down what the next turn needs, `<scratchpad>/push_state.md` above all, before the push, since nothing can be written after it.
- `judge_run.py` holds a lock on `judge_run.lock` in the repository's `.git` folder for as long as it watches. While it is held `.claude/hooks/ci_wait.py` refuses every tool call, an agent's included, and drops the continue reminder ([[a-continue-reminder-runs-only-with-autopilot]]). A message from the user opens the calls until that turn ends, and a notice that an agent or a command has finished, arriving meanwhile, leaves them open: on 2026-12-23 the user agreed to this, after seven such notices had shut the calls on work they had just asked for. A notice opens nothing by itself. The lock goes with the process, so a watcher that died leaves nothing shut: start it again at once.
- The judge waits for every run of the push to end before it says anything final. There is no early red verdict, which would set off tracing in the middle of a run.
- The verdict's notification starts the work again ([[work-is-pushed-after-each-verdict]]).
