---
name: a-finished-task-is-deleted
description: "When a task in Claude Code's structured task list is finished, mark it completed and then delete it at once, so the list holds only open work."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-07T02:33:51.822Z
---

# A finished task is deleted

When a task in the structured task list (TaskCreate/TaskUpdate) is finished, call TaskUpdate with status `completed`, then right away call it again with status `deleted`. A task that turns out to be unneeded is just deleted.

**Why:** `completed` only changes the status, so the task stays in the list. Compaction doesn't remove it either. The rule to delete finished tasks used to come from an autopilot reminder, and it was lost when the reminders were replaced by hooks, so finished tasks piled up and the user couldn't see what work was left. The user wants both steps: mark the task completed, then delete it.

**How to apply:** do both steps as soon as the work is done. For a push, that means once its run is judged and its issues are closed. Keep the record of what was done in the push state file and in the issues. After a compaction, run TaskList and delete any task that is already completed. `.claude/hooks/guard_task.py` enforces this. A PostToolUse hook on TaskUpdate records each completed task and says to delete it. A Stop hook won't let the turn end while a completed task is still in the list. Related: [[rules-arrive-through-hooks]].
