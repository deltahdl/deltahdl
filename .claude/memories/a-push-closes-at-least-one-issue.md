---
name: a-push-closes-at-least-one-issue
description: "Every push carries one whole group (its first issue, the other open issues of that issue's subclause and every open issue whose fix goes through code the first issue's fix changes; for a first issue labelled 'dead code', every open 'dead code' issue with its clause label, or with none, in place of its subclause's) and finishes each issue in it, closed once the push's runs are judged clean; each issue's work goes in commits of its own, the push goes once every issue of the group has its fix and tests written, at most one group's changes stay unpushed, and the next push waits for the verdict; an issue holding more than one problem is split first; only a red-run fix or a change the user asks for may finish none."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-12-12T18:21:01.018Z
---

# A push closes at least one issue

Every push finishes at least one issue, closed by hand once the push's runs are clean ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)). It carries one whole group, as [a-finding-joins-the-push-or-is-filed](a-finding-joins-the-push-or-is-filed.md) bounds it: the group's first issue, the other open issues of that issue's subclause, and every open issue whose fix goes through code the first issue's fix changes, issues split off or filed into the group during the work included. When the first issue is labelled `dead code`, every open `dead code` issue with the same clause label (`§N` or `Annex X`) takes the place of the issues of its subclause; when the first carries no clause label, every open `dead code` issue carrying none does. An issue of the group labelled `needs decision`, or carrying a label the run skips, stays out of the push, and so does one found partway to need a decision: it is labelled and the push goes without it. An issue found holding more than one problem is split, before its work starts or partway through, whenever that is found ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)).

Each issue's work goes in commits of its own, each naming it with `Refs #N`, so that a failure in the run can be traced to the commit that caused it. The push goes as soon as every issue of the group has its fix and its tests written. At most that one group's changes stay unpushed in the tree, and the next push goes only once `.claude/scripts/judge_run.py` has judged this one's runs.

**Why:** CI checks a push at its head, so the push is what lands on `main` checked. A string of pushes that each work on an issue and none finishes it leaves an issue half fixed on `main`, its cases never tested together as [fixing-a-problem-in-full](fixing-a-problem-in-full.md) asks, and the open issue list stops saying what is still wrong. A group's issues share a subclause or the code their fixes go through, so checking them together costs one long CI run for the group rather than one for each issue. The price is that a red run holds every issue of the group open until its fix's runs are clean, and the more a push holds, the longer the cause takes to find; commits kept to one issue each keep that search short.

`dead code` issues group by clause label instead, because grouping them by subclause or shared code left most of them alone in their pushes, each costing a full CI run. Deleting code nothing reaches changes nothing deltahdl does, so a red run on such a push is nearly always a build error or a test still calling a deleted definition, which the one-issue commits point to directly; the user chose this grouping for that reason.

Two kinds of push may finish nothing:

- the fix for a red run of the session's own push, which goes in a push of its own; it does finish every issue the red push meant to finish, and those close once its own runs are clean;
- a change the user asks for directly.

**How to apply:** Before starting an issue's work, check that it holds one problem, and split it when it holds more. Work the group's issues one after another, each in commits of its own naming it with `Refs #N` on its own line, and push once the last of them has its fix and tests; each commit message says which issue it finishes. A finding related to the group's named issue rides in that push, and any other is filed ([a-finding-joins-the-push-or-is-filed](a-finding-joins-the-push-or-is-filed.md)). After the runs, close each finished issue per [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md).
