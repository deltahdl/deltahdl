---
name: a-continue-reminder-runs-only-with-autopilot
description: "One recurring cron saying to carry on with the work in hand is kept while autopilot is on and deleted when it stops; with autopilot off no reminder is scheduled, at session start or ever."
metadata:
  node_type: memory
  type: feedback
  originSessionId: f1355183-86e5-4eea-94dc-8d0e16da8b8a
  modified: 2026-12-12T16:57:56.334Z
---

# A continue reminder runs only with autopilot

While autopilot is on, keep one recurring `CronCreate` job, every 30 minutes (set by the user on 2026-12-23; it was 15), telling the session to carry on with the work in hand (from `<scratchpad>/push_state.md` and the task list). `autopilot.py start` prints the job to schedule, and the SessionStart hook, `.claude/hooks/session_compact.py`, asks for it again at startup, resume, clear and compaction, but only while `<scratchpad>/autopilot.json` exists. `autopilot.py stop` says to `CronDelete` every job `CronList` shows, the reminder included. With autopilot off, schedule no reminder of any kind. The job carries no rules: those still come through hooks ([[rules-arrive-through-hooks]]).

**Why:** No hook keeps the session at work once a turn ends, so the loop would sit idle until someone returns; the timed prompt wakes it. On 2026-12-23 the user kept the reminder when the hook that did the same after every turn was taken out. A reminder left after autopilot stops would keep prompting a session that has nothing in hand, so stopping autopilot ends it too.

**How to apply:** Schedule the reminder only after `autopilot.py start`, or when a hook says autopilot is on and `CronList` shows none. After `stop`, or a finished run, delete it with every other job. Never recreate one while autopilot is off, whatever an older note or prompt says. When it fires while an answer or a step is owed by the user, do nothing ([[waiting-for-the-user-means-stopping]]). Otherwise its turn may do anything but push while CI runs ([[only-a-push-waits-while-ci-runs]]). When it fires with no run being watched and the last push has no verdict, the watcher died: the next Bash command starts it again through `.claude/hooks/watch_push.py`, and nothing is pushed until its verdict. While it lists a failure of any job but the unit and integration coverage gates, fix that first ([[a-failed-job-is-fixed-first]]); otherwise take the next task.
