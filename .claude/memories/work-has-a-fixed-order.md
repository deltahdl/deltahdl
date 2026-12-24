---
name: work-has-a-fixed-order
description: "Work goes in four levels, checked by .claude/hooks/priorities.py: first anything outside src/, lib/cpp/ and test/src/; second what fails in deltahdl.yml, only the gaps of assert-coverage-unit-tests left out; third the tasks in the task list; last autopilot. Work on deltahdl for a lower level is refused while a higher one is open."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-23T00:00:00.000Z
---

# Work has a fixed order

1. **Work outside `src/`, `lib/cpp/` and `test/src/`**: hooks, scripts, workflows, memories. It is open while a file there is changed and not committed, while a commit of it could be pushed and is not, and while a workflow other than `deltahdl.yml` fails.
2. **What fails in `deltahdl.yml`**, every job but `assert-coverage-unit-tests`. The gaps of `assert-coverage-integration-tests` are part of this level.
3. **The tasks in Claude Code's task list.**
4. **Autopilot**, whose list is the gaps of `assert-coverage-unit-tests`.

**Why:** On 2026-12-23 a run was red in two lint jobs, their fixes were committed but refused at the push, and the session meanwhile read code for another bug. Nothing stopped it, since the hooks looked only at pushes. The user asked for hooks rather than promises, and then set these four levels.

**How to apply:**

- `.claude/hooks/priorities.py` runs before every Agent, Bash, Read, Edit and Write call. For one that works on deltahdl it finds the highest level with open work, and refuses the call when it is for anything else. It reads the verdict in `judge_run.json`, the notes `watch_push.py` leaves of jobs that failed before the verdict, git's state, and the task files in `~/.claude/tasks/<session>/`.
- Say what a change is for where it is declared: `lrm.py work --for <name> <clause> ...`, the name being the failure as the verdict writes it, or an issue in an open task's title. The commit's message and an agent's prompt name it too.
- Once every fix of a level is committed and can go out, nothing else of deltahdl is even read until it is pushed. A fix that waits for a run it would cancel, or for the verdict, holds nothing back ([[only-a-push-waits-while-ci-runs]]).
- A commit that mends a failed job of any workflow names the job, or the hook goes on counting it as open.
- The hook can't tell what a plain read is for, nor see what a script reads. While levels 1 and 2 are open it says what comes first at each read, and the rest is for the session to keep to.
- A finding is filed as an issue at once ([[a-finding-goes-in-the-first-push-that-can-take-it]]) and gets a task when it is to be worked before autopilot.
