---
name: commands-run-in-the-background
description: Send every command that can go to the background there, with run_in_background or Monitor, its output in a scratchpad file, and never follow it with a foreground wait.
metadata:
  node_type: memory
  type: feedback
  originSessionId: 27e0be22-8d03-49f3-9685-98b0b82cf6ca
  modified: 2026-12-17T04:30:00.000Z
---

# Commands run in the background

Run as many commands as possible in the background: use a `Bash` call with `run_in_background: true`, or use `Monitor` when the events along the way matter more than the result. Keep a command in the foreground only when it is quick and the very next call needs its output, such as a `git status` or a file read. Installs, builds, sweeps of `gh` calls, long `grep` or `find` runs and every watch of a CI run go in the background.

**Why:** The user wants it. A foreground command holds the turn for as long as it runs, so the user cannot type, and the hooks' rules and notifications due in that time wait behind it. A background command frees the turn as soon as it starts.

**How to apply:**

- Write the output to a file in the scratchpad and read it once the notification arrives.
- Give a command that might not end a time limit. macOS has no `timeout`, so use `perl -e 'alarm <seconds>; exec @ARGV' <command>`.
- Never follow a background command with a foreground wait: no `sleep`, no `until` loop, and no rereading of its output file until it fills.
- Meanwhile do only work of the task in progress that does not depend on the result, and end the turn once none is left. Nothing of another task is read, tried, drafted or written while a build, a test or a run goes, whichever workflow it is: `.claude/hooks/priorities.py` refuses a call that names another open task or its issue. A push that starts `deltahdl.yml` waits for the command to end, since nothing is done while that run goes on ([[nothing-is-done-while-deltahdl-yml-runs]]).
- After a push, watch its runs with `gh run watch <id> --interval 15` as a background command, one for each run; `.claude/hooks/ci_wait.py` says so once the push is out. From 2026-12-23 a hook had done it out of sight, because a promise to do it had not been kept often enough. On 2026-12-29 the user had that hook and its script taken out: a watch has to stand in the list of background commands, end when the run ends, and do nothing `gh` does already. Keep the interval: a 3-second poll trips GitHub's rate limit over a long run.
