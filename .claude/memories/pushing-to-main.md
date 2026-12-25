---
name: pushing-to-main
description: Commit straight to main and push a finished change without asking and without waiting for a CI run; the repository has no pull requests, and no branch but main ever goes to the remote, not even a backup.
metadata:
  node_type: memory
  type: feedback
  originSessionId: 03cfcaf6-69fa-40b2-b2b5-b6a99bf34be9
  modified: 2026-12-23T00:00:54.000Z
---

# Pushing to main

Commit to `main` and push finished work without asking first. Never suggest a pull request or a review cycle.

A push doesn't wait for a CI run that is still going. On 2026-12-24 the user had the hooks that made it wait removed, and kept two things: an issue is closed only once CI has verified it ([[closing-an-issue-once-its-run-is-clean]]), and what is started is finished first ([[finish-what-is-started]]).

Never push any other branch to the remote, not even a short-lived backup of unfinished or stashed work. On 2026-12-17 the user had a stash backup branch removed at once. Work that must be saved off the laptop is committed and pushed to `main`, even when that turns CI red.

**Why:** No pull requests exist here, so CI is the only review a change gets. A push cancels the unfinished runs of the workflows it starts, and the new run holds the older commits too, so what the older run had yet to show is shown there. The user wants `main` to be the only branch on the remote.

**How to apply:** Break work into ordered commits, not branches. When work on this machine is at risk, commit it to `main` and push; since 2026-12-25 `whole_task.py` refuses a push that finishes only part of a task, so unfinished work is committed and the user is given the command to push it. Never create a remote branch. See [verifying-through-ci](verifying-through-ci.md).
