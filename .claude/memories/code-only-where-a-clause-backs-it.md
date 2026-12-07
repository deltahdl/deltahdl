---
name: code-only-where-a-clause-backs-it
description: "deltahdl holds only code that directly supports a clause of IEEE 1800-2023; code no sentence backs is never written, and code found unbacked is filed as 'needs decision' for a person, who alone decides whether it is removed."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-07T03:32:44.210Z
---

# Code only where a clause backs it

deltahdl holds only code that directly supports a clause of IEEE 1800-2023. Code that no sentence backs is never written. Code found to be unbacked is filed as an issue labelled 'needs decision'. The issue names the code, the tests that assert it and the clauses read. Only a person decides whether that code is removed. Nothing is removed, and no removal is planned or pushed, without that decision.

**Why:** a structure pattern naming one member twice, `'{a: 1, a: 2, b: 3}`, was reported as an error, and tests asserted it. Yet none of §10.9.2, §10.9 or §5.10 makes a repeated member key an error; only a repeated array index is one (§10.9.1). The user ruled that deltahdl should not hold code that does not directly support the standard. Then, when a sweep issue said unbacked code would get removal issues, they said that decision is a person's.

**How to apply:**

- Before writing code, name the sentence it carries out. A report, an acceptance, a value or a VPI property with no such sentence is not written.
- When existing code turns out to have no clause behind it, file it as 'needs decision' and leave the code and its tests alone. #9200 is the sweep of all of `src/` for such code; it is left for a person to schedule.
- A silence in the standard still goes to 'needs decision' when the question is whether to add behavior ([[lrm-source-of-truth]]).
- The hooks show this rule with every prompt, commit, gh issue command and first edit.

Related: [[every-change-is-held-against-the-lrm]], [[adherence-is-the-goal]], [[a-question-the-rules-answer-is-not-a-decision]].
