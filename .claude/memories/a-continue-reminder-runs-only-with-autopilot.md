---
name: a-continue-reminder-runs-only-with-autopilot
description: "One recurring cron saying to carry on with the work in hand is kept while autopilot is on and deleted when it stops; with autopilot off no reminder is scheduled, at session start or ever."
metadata:
  node_type: memory
  type: feedback
  originSessionId: f1355183-86e5-4eea-94dc-8d0e16da8b8a
  modified: 2026-12-10T13:48:24.128Z
---

# A continue reminder runs only with autopilot

While autopilot is on, keep one recurring `CronCreate` job, every 15 minutes, telling the session to carry on with the work in hand (from `<scratchpad>/push_state.md` and the task list). `autopilot.py start` prints the job to schedule, and the SessionStart hook, `.claude/hooks/session_compact.py`, asks for it again at startup, resume, clear and compaction, but only while `<scratchpad>/autopilot.json` exists. `autopilot.py stop`, and the Stop hook when a run finishes, say to `CronDelete` every job `CronList` shows, the reminder included. With autopilot off, schedule no reminder of any kind. The job carries no rules: those still come through hooks ([[rules-arrive-through-hooks]]).

**Why:** On 2026-12-07 a response broke off with an API error in the middle of a red-run fix. The Stop hook that keeps the loop going did not run, and the session sat idle for seven hours until the user came back, so a timed prompt was added to wake the session. At first it was kept in every session, and the autopilot stop step spared it. On 2026-12-10 the user stopped autopilot and found the reminder still scheduled, recreated by the session-start rule. They decided that stopping autopilot has to end the reminder too.

**How to apply:** Schedule the reminder only after `autopilot.py start`, or when a hook says autopilot is on and `CronList` shows none. After `stop`, or a finished run, delete it with every other job. Never recreate one while autopilot is off, whatever an older note or prompt says. When it fires and a push is waiting on CI, read the judge output; when a red run has not been fixed, fix it; otherwise take the next task.
