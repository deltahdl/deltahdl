---
name: a-finished-task-is-deleted
description: "When a task in Claude Code's structured task list is finished, set its status to deleted rather than completed, so the list holds only open work."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-07T02:10:54.701Z
---

When a task in the structured task list (TaskCreate/TaskUpdate) is finished, or turns out to be unneeded, call TaskUpdate with status `deleted`. Do not leave it as `completed`.

**Why:** `completed` only changes the status, so the task stays in the list. Compaction doesn't remove it either. The rule to delete finished tasks used to come from an autopilot reminder, and it was lost when the reminders were replaced by hooks, so finished tasks piled up and the user couldn't see what work was left.

**How to apply:** delete each task as soon as its work is done. For a push, that means once its run is judged and its issues are closed. Keep the record of what was done in the push state file and in the issues. After a compaction, run TaskList and delete any task that is already finished. `.claude/hooks/guard_task.py`, a PreToolUse hook on TaskUpdate, refuses status `completed` and points to `deleted`. Related: [[rules-arrive-through-hooks]].
