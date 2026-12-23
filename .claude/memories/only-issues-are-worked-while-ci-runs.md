---
name: only-issues-are-worked-while-ci-runs
description: "From the moment a push's runs are watched until judge_run.py gives its verdict, the session works on issues alone: it reads what they need and files, updates, links and closes them. No fix is traced or drafted, and nothing in the repository is edited, committed or pushed, save what the user asks for in a message sent during the run. The whole run is judged; there is no early verdict."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-23T00:00:00.000Z
---

# Only issues are worked while CI runs

After a push, `judge_run.py` is started in the background, and until its verdict arrives the only work is on issues: reading the code, tests, past runs and clauses an issue turns on, here or through agents, and filing, updating, linking and closing issues. An issue whose proof is the run being watched waits for the verdict; one that an earlier green run already proves does not. No fix is traced or drafted, no file of the repository is edited, `.claude/` included, nothing is committed or pushed, and the watcher's output is not looked at. What the user asks for in a message sent during the run is done in full.

**Why:** On 2026-12-20 the user had everything stop during a run, after a session had spent run after run tracing issues and writing drafts. On 2026-12-23 they asked why issues could not be worked then, since a change to an issue does nothing to deltahdl's code or to the run, and agreed that such work goes on during every run without their asking first.

**How to apply:**

- Bring `<scratchpad>/push_state.md` up to date before the push, then start `judge_run.py` and go on with the issues it leaves. End the turn once no issue can be worked.
- `judge_run.py` holds a lock on `judge_run.lock` in the repository's `.git` folder for as long as it watches. While it is held `.claude/hooks/ci_wait.py` lets through reading, agents, the `gh issue` commands that create, edit, comment on, close and reopen, `gh label create`, `lrm.py related`, and an `Edit` or `Write` of a file in the scratchpad. It refuses every other call. A script is refused, since the hook cannot see what it does: run its steps as commands of their own, and give an issue's text with `--body-file`.
- A message from the user opens every call until that turn ends. One sent while a turn is still running waits in a queue and opens the calls for the turn it starts, so the end of the running turn leaves them open while it waits: on 2026-12-23 the end of the turn before had shut the calls on work the user had just asked for (#13963). A notice that an agent or a command has finished, arriving meanwhile, leaves them open too: on 2026-12-23 the user agreed to this, after seven such notices had shut the calls on work they had just asked for. A notice opens nothing by itself, and neither does the continue reminder, whose turn is held to issues ([[a-continue-reminder-runs-only-with-autopilot]]). The lock goes with the process, so a watcher that died leaves nothing shut: start it again at once.
- The judge waits for every run of the push to end before it says anything final. There is no early red verdict, which would set off tracing in the middle of a run.
- The verdict's notification starts the rest of the work again ([[work-is-pushed-after-each-verdict]]).
