---
name: nothing-is-done-while-deltahdl-yml-runs
description: "While a run of deltahdl.yml is going the session does nothing at all, and no push that would start deltahdl.yml again goes out; the hooks refuse both, only what the user asks for in a message is done, and only the user lifts either."
metadata:
  type: feedback
---

# Nothing is done while deltahdl.yml runs

Two restrictions hold from the moment a push starts `deltahdl.yml` until that run has ended. No work is done, read-only work, drafts and task or memory upkeep included. No push that would start `deltahdl.yml` again goes out, not even one the user asks for. `.claude/hooks/ci_wait.py` and `.claude/hooks/push_runs.py` refuse both. This note holds whose choice they are.

**Why:** The user first asked for this on 2026-12-20, after run upon run had been spent on tracing and drafts. They had it loosened in steps and the last of it removed by 2026-12-24, and had both restrictions put back on 2026-12-26, for `deltahdl.yml` alone.

**How to apply:**

- Only the user lifts or loosens either. A run of another workflow holds nothing up.
- What the user asks for in a message is done in the turn it starts, and nothing beyond it, whenever they sent it: during the run or before the push that began it. A push asked for then is made once the run has ended, and the user is told so.
- A turn whose own push starts a run ends with that push, whoever started the turn.
- Autopilot's continue reminder may be scheduled, listed and deleted at any time, a run or no run, as the user decided on 2026-12-27. It is still dropped when it comes due during a run.
- Everything the next turn needs is written before the push, and no build is left running behind it. The one background command is `gh run watch` on the run, whose end starts the work again.
- The hook asks GitHub whether a run is going, so it knows of one started by hand as well. When GitHub does not answer, the call waits.
