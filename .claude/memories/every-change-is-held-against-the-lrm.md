---
name: every-change-is-held-against-the-lrm
description: "Every change to deltahdl (src/, test/, lib/) is held against the clauses it rests on, read whole and declared with lrm.py work before the change, whether or not anything is claimed; the hooks refuse edits and commits until then."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-07T02:56:28.160Z
---

# Every change is held against the LRM

Adherence to IEEE 1800-2023 is a property of the change itself, not of what is said about it. Before anything under `src/`, `test/` or `lib/` changes, show each clause the change rests on with `python3 .claude/scripts/lrm.py show`, hold the code or test against those sentences, and declare them with `python3 .claude/scripts/lrm.py work <clause> ...`. The commit cites every declared clause and says what the change does under each.

**Why:** the citation hooks only checked claims: a clause had to be read only once something cited it. So a change to deltahdl's code or tests could be written and committed with no clause read at all. The user made clear that every change must be measured against the standard, not only the ones that make a claim.

**How to apply:**

- A fix, a new test, a refactor, a lint or red-run fix and a test rename all declare first. A refactor or lint fix names the clauses of the code it touches and keeps their behavior.
- A point no sentence settles is filed as 'needs decision' and left unchanged.
- The hooks enforce this. `guard_edit.py` refuses an edit under `src/`, `test/` or `lib/`, and `guard_bash.py` refuses a shell write there, until a declaration exists whose clauses have all been shown whole since the last compaction. A commit touching those paths must cite every declared clause, and a successful commit uses the declaration up. A compaction clears it too.
- Tooling, CI and docs outside those paths need no declaration, because the standard says nothing about them. That includes `scripts/` (the sv-tests runner and the subclause-citation check): asked on 2026-12-06 whether to gate it as well, the user chose to keep the gate on `src/`, `test/` and `lib/` alone.

Related: [[lrm-source-of-truth]], [[adherence-is-the-goal]], [[rules-arrive-through-hooks]].
