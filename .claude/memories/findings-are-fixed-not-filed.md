---
name: findings-are-fixed-not-filed
description: "Every problem found while working is fixed and tested in the push being worked on, whatever code its fix goes through, and no push goes out leaving a known finding behind; no issue is filed for it. The one exception is a problem that needs a person's decision: it is filed, labelled 'needs decision' with every other label it needs, and left until decided."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 86699205-8167-4d43-95d1-668dd7cf1a13
  modified: 2026-12-17T04:30:00.000Z
---

# Findings are fixed, not filed

A problem met while working is corrected as part of that work, in the push being worked on, and gets no issue of its own. This covers every kind of finding, whether it breaks a rule of a standard, leaves a case untested or has no rule behind it, such as a misleading message or a fault in a script. It holds whatever code the fix goes through, however the finding was made, and for a finding made while fixing another.

- **The fix is whole.** It reaches every case of the problem, each with its test ([fixing-a-problem-in-full](fixing-a-problem-in-full.md)), and is held against the clauses it rests on like any other change ([every-change-is-held-against-the-lrm](every-change-is-held-against-the-lrm.md)).
- **It goes in the same push,** the one being worked on when it is made, in commits of its own. They name no issue, so the message is the record of the finding: what deltahdl did, what the clause requires, and what deltahdl does now. That push does not go out until every finding made so far has its fix and tests, and none is put off to a later one. A finding made while fixing a red run goes in the push that fixes the run. One made while a push awaits its verdict, or by the run itself, goes in the push being prepared then. It is written in `push_state.md` and the task list the moment it is made, since nothing else holds it until it is pushed.
- **The findings stay when the push grows too large.** The group's listed issues whose work has not begun go back to the list to make room ([a-push-closes-at-least-one-issue](a-push-closes-at-least-one-issue.md)).
- **A problem an open issue already lists is not a finding.** It is worked when that issue's turn comes. A new case of such a problem is one, and since one fix corrects the problem, the issue joins the group and closes with it. When that issue is labelled `needs decision`, or carries a label the run skips, the case is added to it instead.

**The one exception is a problem that needs a person's decision.** It is filed as an issue at once, labelled `needs decision` together with every other label it needs ([issues-carry-a-standard-and-a-clause-label](issues-carry-a-standard-and-a-clause-label.md)), and gets no fix and no test until it is decided. That label is only for a question the rules and the standard leave open ([a-question-the-rules-answer-is-not-a-decision](a-question-the-rules-answer-is-not-a-decision.md)). The usual cases are a point no sentence of the standard settles ([lrm-source-of-truth](lrm-source-of-truth.md)), code that runs with no clause behind it ([code-only-where-a-clause-backs-it](code-only-where-a-clause-backs-it.md)), and a fix that would loosen a gate or a hook or reverse a decision of the user's ([rules-are-weighed-in-three-tiers](rules-are-weighed-in-three-tiers.md)). Being large, hard or unrelated to the work in hand makes nothing a decision.

A fault in a tool kept in another repository falls outside this rule, since its code is not changed from here ([problems-in-other-repositories-are-filed](problems-in-other-repositories-are-filed.md)).

**Why:** On 2026-12-16 the user ended the filing of findings and kept it only for what needs a decision. A filed finding leaves deltahdl as wrong as it was and waits behind every issue already open, over 2,000 of them that day; a fixed one is done. A decision is the one thing Claude cannot supply, so that is what an issue still has to carry to a person. The fix goes in the same push because a finding put off to a later one, with no issue to hold it, can be lost with the session.

**How to apply:** For each finding, ask whether the rules, the issues and the standard settle what the fix must do. When they do, fix it. When they do not, search the tracker for an open issue on the same question, and file one only when there is none, with the source that reproduces it in the body. A survey of the standard works the same way: take one section at a time, and fix what it turns up before reading the next, so that the tests and commits on `main` show how far it has got. `.claude/hooks/filing.py` refuses a `gh issue create` for deltahdl that does not carry `needs decision`.
