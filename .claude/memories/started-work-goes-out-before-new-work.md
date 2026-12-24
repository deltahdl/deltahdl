---
name: started-work-goes-out-before-new-work
description: "When choosing the next task, finish and push every task whose work has begun (fixes written or staged first, then partial work: traced, planned or with tests begun), oldest first and each re-read against HEAD, before starting any untouched issue, so started work leaves the task list before new work joins it. A task the user gives directly is started at once unless they place it elsewhere."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-23T00:00:54.000Z
---

# Started work goes out before new work

When the push in flight is judged, its verdict lists no failure of a job other than the unit and integration coverage gates ([[a-failed-job-is-fixed-first]]) and the next task is chosen, any task whose work has begun comes before an issue nobody has touched yet:

1. a fix already written, whether staged in the scratchpad or uncommitted in the working tree;
2. partial work: an issue traced, planned, rewritten or with some tests or code begun.

Within each kind, oldest first, each push waiting for the last one's verdict per [work-is-pushed-after-each-verdict](work-is-pushed-after-each-verdict.md). Each is re-read against the current HEAD, and its clauses are shown and declared again, before it is staged.

**Why:** While written fixes wait behind new issues, the task list only grows and finished work never lands. Finished work, and then partial work, leaves the list before new work joins it, and CI tasks come earliest.

**How to apply:** After a verdict that lists no failure, take first the tasks whose subject begins "Push" or whose work is staged, then the tasks with traces, plans or partial code, and only then an untouched issue. A finding counts as started work from the moment it is made: it is filed as an issue, and its fix goes in the push being worked on or first in the next, ahead of any untouched issue ([a-finding-goes-in-the-first-push-that-can-take-it](a-finding-goes-in-the-first-push-that-can-take-it.md)). CI tasks (changes to `.github/workflows/` and the CI configuration the user asks for) come earliest of all, ahead of written fixes; only the push in flight and the failures the last verdict lists go before them. Any other task the user gives directly is placed where the user says; when they say nothing, it is started at once, without asking, as the user settled on 2026-12-22.
