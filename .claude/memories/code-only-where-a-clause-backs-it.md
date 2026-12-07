---
name: code-only-where-a-clause-backs-it
description: "deltahdl holds only code that directly supports a clause of IEEE 1800-2023; code no sentence backs (a report of a form no clause forbids, say) is never written, and code found unbacked is removed with the tests that assert it."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-07T03:24:11.631Z
---

# Code only where a clause backs it

deltahdl holds only code that directly supports a clause of IEEE 1800-2023. Code that no sentence backs is never written. Code found to be unbacked is removed, together with every test that asserts it, in a push of its own. Its commit says what each removed test asserted and which clauses were read.

**Why:** a structure pattern naming one member twice, `'{a: 1, a: 2, b: 3}`, was reported as an error, and tests asserted it. Yet none of §10.9.2, §10.9 or §5.10 says a repeated member key is an error; only a repeated array index is one (§10.9.1). Asked whether to keep the report while the question waited for a decision, the user answered that deltahdl should not hold code that does not directly support the standard.

**How to apply:**

- Before writing code, name the sentence it carries out. A report, an acceptance, a value or a VPI property with no such sentence is not written.
- When reading existing code, a check or behavior that no clause supports is a finding. Its issue asks for the code's removal and names the clauses read. It is not left in place pending 'needs decision'.
- A silence in the standard still goes to 'needs decision' when the question is whether to add behavior ([[lrm-source-of-truth]]). Until it is decided, deltahdl holds no code and no test for it.
- The hooks show this rule with every prompt, commit, gh issue command and first edit.

Related: [[every-change-is-held-against-the-lrm]], [[adherence-is-the-goal]], [[a-deleted-test-leaves-its-cases-shown]].
