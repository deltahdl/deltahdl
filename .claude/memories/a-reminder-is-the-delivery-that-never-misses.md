---
name: a-reminder-is-the-delivery-that-never-misses
description: "A reminder repeating a memory is no reason to cut it: a memory is read only when recall finds it relevant, while a reminder reaches every session of its form every 15 minutes; judge a reminder over every form that schedules it, byissuefloor's loop set included."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-11-28T14:17:11.978Z
---

# A reminder is the delivery that never misses

A reminder that says what a memory already says is doing its job, not wasting a slot. It is never cut for that overlap.

**Why:** A memory file is opened only when recall judges it relevant to the turn in hand, and its index line is one line among dozens, so a rule held only in memory can go unread exactly when it matters. A reminder in `.claude/skills/autopilot/SKILL.md` fires on its cron in every session of its form, whatever the session is thinking about. The reminders are there to carry what must reach the session regardless of recall, and the overlap with a memory is the point.

**How to apply:**

- Judge a reminder by what reaching the session every 15 minutes does: whether it states a rule the work keeps needing, whether its wording is still right, and whether it conflicts with another reminder or a memory. Never by whether a memory covers it.
- Weigh the reminders of the form actually in use. `reminders-only` schedules the standing table alone; every loop form, `byissuefloor` included, adds the loop command and its own table on top, so a change is checked against both tables together.
- A reminder that has gone wrong is rewritten, and two that state the same matter are merged into one, per [a-reminder-states-one-matter](a-reminder-states-one-matter.md).
