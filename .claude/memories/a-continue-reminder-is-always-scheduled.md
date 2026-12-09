---
name: a-continue-reminder-is-always-scheduled
description: "Every session keeps one recurring cron whose prompt says to carry on with the work in hand, since an interrupted response ends the turn with no Stop hook and nothing else wakes the session."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-08T15:41:06.708Z
---

# A continue reminder is always scheduled

Keep one recurring `CronCreate` job, every 15 minutes, telling the session to carry on with the work in hand (from `<scratchpad>/push_state.md` and the task list). At the start of a session and after each compaction, check `CronList` and schedule the job again if it is gone; the SessionStart hook, `.claude/hooks/session_compact.py`, says so at startup, resume, clear and compaction, and the autopilot skill's stop step spares the job. It carries no rules: those still come through hooks ([[rules-arrive-through-hooks]]).

**Why:** On 2026-12-07 a response broke off with an API error in the middle of a red-run fix. The Stop hook that keeps the loop going did not run, and the session sat idle for seven hours until the user returned. The user pointed out that this is what the reminders are for: a timed prompt makes the session continue.

**How to apply:** Its prompt only says to carry on; it does not repeat any rule. When it fires and a push is waiting on CI, read the judge output; when a red run has not been fixed, fix it; otherwise take the next task.
