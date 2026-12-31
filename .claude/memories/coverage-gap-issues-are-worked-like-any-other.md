---
name: coverage-gap-issues-are-worked-like-any-other
description: "An issue labelled `assert-coverage-unit-tests` is worked the way an issue with any other label is: no place of its own in the order, no task or push shared with other issues, and no number of gaps to reach."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 871115a9-d923-4437-8622-237967952f4b
  modified: 2026-12-31T15:54:23.552Z
---

# Coverage gap issues are worked like any other

An open issue labelled `assert-coverage-unit-tests` gets its turn, its task and its push the way an issue with any other label does ([[one-indivisible-problem-per-issue]]). A push closes the gaps its one issue lists, however few they are, and no gap is taken along to raise their number. The same holds for `assert-coverage-integration-tests`, since one set of rules covered both.

**Why:** On 2026-12-31 the user ended the rules that had set these issues apart since 2026-12-21, and gave no reason. The last push made under them held 41 issues. The label's place in the order would then have kept 99 open issues ahead of the removal of the synthesizer, which the user had just asked for.

**How to apply:**

- Don't suggest gathering gaps for one push again, and don't put the label ahead of other work.
- The job of the same name is another matter. It fails until the last gap is closed, so its failure holds nothing back, and it is never weakened ([[never-weakening-a-gate]]).
