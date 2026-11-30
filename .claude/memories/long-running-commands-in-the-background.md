---
name: long-running-commands-in-the-background
description: Send every command that can go to the background there, with run_in_background or Monitor, its output in a scratchpad file, and never follow it with a foreground wait.
metadata:
  node_type: memory
  type: feedback
  originSessionId: 27e0be22-8d03-49f3-9685-98b0b82cf6ca
  modified: 2026-11-30T07:57:13.412Z
---

# Long-running commands in the background

Run as many commands as possible in the background: use a `Bash` call with `run_in_background: true`, or use `Monitor` when the events along the way matter more than the result. Keep a command in the foreground only when it is quick and the very next call needs its output, such as a `git status` or a file read. Installs, builds, sweeps of `gh` calls, long `grep` or `find` runs and every watch of a CI run go in the background.

**Why:** The user asked for it. A foreground command holds the turn for as long as it runs, so the user cannot type, and every scheduled reminder due in that time waits behind it. A background command frees the turn as soon as it starts.

**How to apply:**

- Write the output to a file in the scratchpad and read it once the notification arrives.
- Give a command that might not end a time limit. macOS has no `timeout`, so use `perl -e 'alarm <seconds>; exec @ARGV' <command>`.
- Never follow a background command with a foreground wait: no `sleep`, no `until` loop, and no rereading of its output file until it fills.
- Carry on with work that does not depend on the result, and end the turn once the result is all that is left to wait for.
- Watch a CI run with `gh run watch <id> --exit-status --interval 60` inside the background command. The default polls every 3 seconds and trips GitHub's rate limit over a long run.
