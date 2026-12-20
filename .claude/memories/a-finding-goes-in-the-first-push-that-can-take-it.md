---
name: a-finding-goes-in-the-first-push-that-can-take-it
description: "Every problem met that no open issue lists is filed as an issue at once, whenever and however it is found, a failure a verdict lists included, and is fixed and tested in the first push that can take the fix, whatever code it goes through, in commits naming the issue. One that needs a person's decision is labelled 'needs decision' with every other label it needs, and left until decided."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 86699205-8167-4d43-95d1-668dd7cf1a13
  modified: 2026-12-19T17:30:00.000Z
---

# A finding goes in the first push that can take it

A problem met while working is filed as an issue the moment it is found, unless an open issue already lists it, and is corrected in the first push that can take its fix. This covers every kind of finding, whether it breaks a rule of a standard, leaves a case untested or has no rule behind it, such as a misleading message or a fault in a script. It holds whatever code the fix goes through, whenever and however the finding was made, and for a finding made while fixing another.

- **It is filed at once.** Search the tracker first, for the problem and not only its symptom. When no open issue holds it, file one with the source that reproduces it in the body and the labels its subject calls for ([issues-carry-a-standard-and-a-clause-label](issues-carry-a-standard-and-a-clause-label.md)). An issue holds one problem ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)), so findings one fix corrects share an issue. No finding is made while a run is watched, since nothing is done then ([[nothing-is-done-while-ci-runs]]).
- **A failure a verdict lists is a finding too.** `judge_run.py` prints beside each failure the open issues that list it; a problem with none beside it is filed, one issue for all the failures one fix corrects.
- **The fix is whole.** It reaches every case of the problem, each with its test ([fixing-a-problem-in-full](fixing-a-problem-in-full.md)), and is held against the clauses it rests on like any other change ([every-change-is-held-against-the-lrm](every-change-is-held-against-the-lrm.md)).
- **It goes in the first push that can take it.** Its commits carry `Refs #N` and say what deltahdl did, what the clause requires and what deltahdl does now, and the issue closes once that push's run is clean. A finding whose fix is not finished does not hold a push that is ready: its issue keeps it, and it is worked first for the next, ahead of any untouched issue, whatever list the run works from.
- **A problem an open issue already lists gets no second issue.** It is worked when that issue's turn comes. A new case of such a problem is added to that issue, and since one fix corrects the problem, the issue joins the push that takes the case and closes with it. When that issue is labelled `needs decision`, or carries a label the run skips, the case waits with it.

**A problem that needs a person's decision is the one finding no push takes.** Its issue is labelled `needs decision` together with every other label it needs ([issues-carry-a-standard-and-a-clause-label](issues-carry-a-standard-and-a-clause-label.md)), and gets no fix and no test until it is decided. That label is only for a question the rules and the standard leave open ([a-question-the-rules-answer-is-not-a-decision](a-question-the-rules-answer-is-not-a-decision.md)). The usual cases are a point no sentence of the standard settles ([lrm-source-of-truth](lrm-source-of-truth.md)), code that runs with no clause behind it ([code-only-where-a-clause-backs-it](code-only-where-a-clause-backs-it.md)), and a fix that would loosen a gate or a hook or reverse a decision of the user's ([rules-are-weighed-in-three-tiers](rules-are-weighed-in-three-tiers.md)). Being large, hard or unrelated to the work in hand makes nothing a decision.

A fault in a tool kept in another repository is filed there instead, since its code is not changed from here ([problems-in-other-repositories-are-filed](problems-in-other-repositories-are-filed.md)).

**Why:** On 2026-12-19 the user asked that every problem met without an issue be given one, in the same message that let a push out once it fixes a single listed failure. A push no longer carries every fix, so what it leaves behind needs a record that outlives the session. Until then a finding made before a push went out got no issue, and a hook, `filing.py`, refused to file one; both are gone. What stands from 2026-12-16 is that filing is not the end of it: a finding left on file keeps deltahdl as wrong as it was, so it is fixed in the first push that can take it rather than waiting behind every issue already open. A decision is the one thing Claude cannot supply, so its issue carries that to a person.

**How to apply:** For each finding, search the tracker, file the issue, then ask whether the rules, the issues and the standard settle what the fix must do. When they do, fix it in the push in hand, or first in the next. When they do not, add `needs decision`. A survey of the standard works the same way: take one section at a time, and file and fix what it turns up before reading the next, so that the tests and commits on `main` show how far it has got.
