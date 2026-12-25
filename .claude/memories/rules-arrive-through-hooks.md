---
name: rules-arrive-through-hooks
description: "A new rule goes into the hook for the action it governs, as a check that refuses where a script can decide it; a memory holds only what no hook enforces and no code in the repository shows, and one that repeats either is deleted."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-24T03:20:53.000Z
---

# Rules arrive through hooks

When a rule arises, put it in the hook for the action it governs: as a check that refuses the breach when a script can decide it, and otherwise in the text that hook shows (`.claude/hooks/rules.py`).

A memory is only for what is left: something no hook enforces and nobody could learn by reading the repository. On 2026-12-23 the user had the memories deleted that repeated a hook's check or described the workflows, scripts and configuration. Write no new one of either kind, and delete a memory once a hook takes its rule over.

**Why:** A memory is read only when recall finds it, and the user has seen rules that lived only in memories ignored. A hook runs at the action itself. A memory that repeats code costs context in every session and goes stale when the code changes.

**How to apply:**

- What a hook says when it lets a call through reaches Claude together with the call's result, so a rule that has to be known before an action is shown at an earlier one: those for a change to deltahdl arrive when its clauses are declared, not at the edit.
- Each text is shown once until the context is compacted or cleared (`rules.once`). Claude Code cuts what a hook says at 10,000 characters, saves the rest to a file and does not ask Claude to read it, so what is shown together has to fit. Until 2026-12-25 the text after a compaction ran to about 15,700 characters, and each of the 385 compactions of the three days before lost all but its first 2,000.
- Attach no rule to the user's messages, since a copy on every message piles up in the session (#5576), and put none in a reminder.
- A preference the code follows but can't state, such as a choice only the user may reverse, may still be a memory: write the choice and its reason, not how the code carries it out.
