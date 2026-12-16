---
name: problems-in-other-repositories-are-filed
description: "A fault found in a tool that lives in another repository, the 10U-Labs checkers included, is filed as an issue there; its code is never changed or released from a deltahdl session."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-15T00:00:00.000Z
---

# Problems in other repositories are filed

When deltahdl's work meets a fault in a tool kept in another repository, such as a 10U-Labs checker that CI installs, Claude files an issue in that repository and leaves its code, its releases and its README alone. Filing needs no permission.

**Why:** On 2026-12-15 Claude held #13001 open for hours asking leave to change and release `assert-cpp-definition-is-used`. The user refused the repair and wanted the faults filed there. With them filed, #13001 was blocked and needed no decision.

**How to apply:** Search that repository's issues first, then file one issue per problem with a small example run on the released version. Link the deltahdl issue to each with GitHub's blocked-by relation, which works across repositories, and don't label it 'needs decision' on that account.

Related: [[a-blocking-issue-is-linked-on-github]], [[one-indivisible-problem-per-issue]], [[a-question-the-rules-answer-is-not-a-decision]].
