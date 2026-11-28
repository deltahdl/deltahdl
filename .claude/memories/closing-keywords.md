---
name: closing-keywords
description: "Nine keywords close an issue from anywhere in a commit message pushed to main, brackets included; no commit writes one, every issue is named with `Refs #N` on its own line, and prose is worded around the nine words."
metadata:
  node_type: memory
  type: project
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-11-28T13:44:46.145Z
---

# Closing keywords

GitHub closes any issue referenced as `fix`, `fixes`, `fixed`, `close`, `closes`, `closed`, `resolve`, `resolves` or `resolved` followed by `#N`, anywhere in a commit message pushed to the default branch. Brackets do not disable it: `Fix the gate (#N)` is read as `fix #N` and closes the issue. A keyword binds to exactly one number, so `Closes #N, #M, #P` closes the first and leaves the rest open while reading as though it closed all three. GitHub can also ignore every keyword in a long message: one naming 64 issues in 103 KB closed none of them.

No commit in this repository writes a closing keyword. An issue is closed by hand once the push's runs show its fix working ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)).

**Why:** Work goes straight to `main`, per [pushing-to-main](pushing-to-main.md), so a keyword closes its issue the moment the push lands, before CI has built or run anything, and nothing reopens it when the run fails.

**How to apply:**

- Name each issue a commit works on, or finishes, with `Refs #N`, one per line:

```text
Refs #N
Refs #M
```

- Write `See #N` or a bare `#N` for an issue the commit only mentions.
- Word the prose so none of the nine words stands before `#N`, rephrasing a title that would read as a keyword. Read the message back with `git log -1` before pushing, per [commit-body-left-unwrapped](commit-body-left-unwrapped.md).
