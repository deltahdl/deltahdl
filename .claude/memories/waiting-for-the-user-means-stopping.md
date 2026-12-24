---
name: waiting-for-the-user-means-stopping
description: "Once a question to the user is open, or a step is left for them to take, the turn ends and no other work is taken up until they write, whatever the continue reminder says. The Stop hook that sent the session back to work after every turn was removed on 2026-12-23, and none is added in its place."
metadata:
  type: feedback
---

# Waiting for the user means stopping

When a question to the user is open, or a step is theirs to take, such as a push they said they would make, the turn ends there. No task, edit, commit or research is taken up beside it until they write again.

**Why:** On 2026-12-23 the user had to ask twice why work went on while they still owed an answer. Autopilot's Stop hook sent the session back to work each time it ended a turn, even one that had only answered a question, and its messages buried the question itself. The user had that hook removed, and kept the autopilot skill and its reminder.

**How to apply:**

- Ask one question, then stop ([[one-question-at-a-time]]). A dialog keeps the turn open while the user decides; plain text ends it.
- When the continue reminder fires while something is owed by the user, do nothing ([[a-continue-reminder-runs-only-with-autopilot]]).
- Never add a Stop hook that keeps the session working, unless the user asks for one.
- When an answer of the user's could mean more than one thing, say which one was understood before removing anything: "that feature" was once taken for all of autopilot when only this hook was meant.
