---
name: started-work-goes-out-before-new-work
description: "When choosing the next task, finish and push every task whose work has begun (fixes written or staged first, then partial work: traced, planned or with tests begun), oldest first and each re-read against HEAD, before starting any untouched issue, so started work leaves the task list before new work joins it."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-08T01:26:13.179Z
---

# Started work goes out before new work

When the push in flight is judged and the next task is chosen, any task whose work has begun comes before an issue nobody has touched yet:

1. a fix already written, whether staged in the scratchpad or uncommitted in the working tree;
2. partial work: an issue traced, planned, rewritten or with some tests or code begun.

Within each kind, oldest first, one push at a time per [a-push-closes-at-least-one-issue](a-push-closes-at-least-one-issue.md). Each is re-read against the current HEAD, and its clauses are shown and declared again, before it is staged.

**Why:** On 2026-12-08 the user saw the task list grow over a twelve-hour stretch while written fixes for #9028, #9073 and #7642 waited behind new issues. They decided that finished work, and then also partial work, must leave the list before new work joins it, and that CI tasks come earliest.

**How to apply:** After a verdict, take first the tasks whose subject begins "Push" or whose work is staged, then the tasks with traces, plans or partial code, and only then an untouched issue. A finding is still filed as an issue when it arises ([a-finding-joins-the-push-or-is-filed](a-finding-joins-the-push-or-is-filed.md)), but it is not started as a task while started tasks remain. CI tasks (changes to `.github/workflows/` and the CI configuration the user asks for) come earliest of all, ahead of written fixes; only the push in flight, and the fix of its red run, go before them. Any other task the user adds directly is placed where the user says; when they say nothing, ask.
