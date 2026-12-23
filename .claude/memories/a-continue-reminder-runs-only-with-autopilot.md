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

While autopilot is on, keep one recurring `CronCreate` job, every 15 minutes, telling the session to carry on with the work in hand (from `<scratchpad>/push_state.md` and the task list). `autopilot.py start` prints the job to schedule, and the SessionStart hook, `.claude/hooks/session_compact.py`, asks for it again at startup, resume, clear and compaction, but only while `<scratchpad>/autopilot.json` exists. `autopilot.py stop`, and the Stop hook when a run finishes, say to `CronDelete` every job `CronList` shows, the reminder included. With autopilot off, schedule no reminder of any kind. The job carries no rules: those still come through hooks ([[rules-arrive-through-hooks]]).

**Why:** A response that breaks off, with an API error for one, runs no Stop hook, so the loop would sit idle until someone returns; the timed prompt wakes it. A reminder left after autopilot stops would keep prompting a session that has nothing in hand, so stopping autopilot ends it too.

**How to apply:** Schedule the reminder only after `autopilot.py start`, or when a hook says autopilot is on and `CronList` shows none. After `stop`, or a finished run, delete it with every other job. Never recreate one while autopilot is off, whatever an older note or prompt says. Its prompt begins with the words `CONTINUE_START` holds in `.claude/hooks/rules.py`, because `.claude/hooks/ci_wait.py` knows it by them and holds its turn to work on issues while CI runs ([[only-issues-are-worked-while-ci-runs]]). When it fires with no run being watched and the last push has no verdict, the watcher died: start `judge_run.py` again and work on issues alone until its verdict. While the last verdict lists failures, fix them and nothing else ([[a-failed-run-is-the-only-work]]); otherwise take the next task.
