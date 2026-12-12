---
name: a-finding-joins-the-push-or-is-filed
description: "A finding under the named issue's subclause, or whose fix goes through code the named issue's fix changes, joins its group, filed as its own issue when it is another problem; relatedness is measured from the named issue only; every other finding is filed, a case of an open issue's problem on that issue."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 86699205-8167-4d43-95d1-668dd7cf1a13
  modified: 2026-12-12T18:21:05.332Z
---

# A finding joins the push or is filed

A finding related to the group's named issue joins the group, and every other finding is filed. The one rule covers every kind of finding, whether it breaks a rule of a standard or has no rule behind it, such as a misleading message or a fault in a script.

- **Related** is a finding that falls under the subclause of the group's named issue (its first, or the one a byissue run names), or whose fix goes through code that issue's fix changes, whether under a rule of a standard or in deltahdl itself. When the named issue is labelled `dead code`, only the second test applies: a dead-code group is chosen by tracing, not by subclause or clause label ([a-push-closes-at-least-one-issue](a-push-closes-at-least-one-issue.md)), so a new finding of dead code joins only when its fix goes through code the group's fixes change, and is otherwise filed for a later group. Relatedness is measured from the named issue only, never from an issue that joined later, so a group does not grow step after step.
  - When it is a case of the problem one of the push's issues holds ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)), it goes on that issue: the fix reaches it, its test joins the push, and the commit that fixes it says so ([fixing-a-problem-in-full](fixing-a-problem-in-full.md)).
  - When it is another problem, it is filed as an issue of its own, or added to the open issue already holding that problem, and that issue joins the group and goes out in the group's push ([a-push-closes-at-least-one-issue](a-push-closes-at-least-one-issue.md)).
- **Anything else** is filed. A case of a problem an open issue already holds is added to that issue's list of cases; the rest becomes an issue of its own. Its issue is worked in its own group, never as one case fixed in passing.

**Why:** A second issue over one problem gives one piece of work two entries, and closing either leaves the other claiming there is something left. A finding fixed in passing lands with no issue, so the tracker never shows it was found, and for a rule of a standard the rule's other cases stay as broken as before with nothing on record to say so.

Filing a related finding as its own issue keeps each issue to one problem; it stays in the group. A group that took in every issue whose code a joined issue's fix touched would grow step after step, far faster than its issues close.

**How to apply:** Before filing anything, whether a finding of research per [research-lives-in-issues](research-lives-in-issues.md) or one the user asked to have tracked, ask whether it is related to the group's named issue, and search the tracker for an open issue of its problem ([searching-for-an-existing-report-before-filing](searching-for-an-existing-report-before-filing.md)).
