---
name: a-push-closes-at-least-one-issue
description: "Every push carries one whole group (its first issue, every open issue whose fix goes through code the first issue's fix changes, and as many more of the run's open issues as tracing shows cheap and safe to add, whatever their labels, subclause or clause, sized anew after each run) and finishes each issue in it, closed once the push's runs are judged clean; each issue's work goes in commits of its own, the push goes once every issue of the group has its fix and tests written, at most one group's changes stay unpushed, and the next push waits for the verdict; the fixes of what is found on the way ride in the same push; only a red-run fix, a push of findings with no group in hand or a change the user asks for may finish none."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-12-17T04:30:00.000Z
---

# A push closes at least one issue

Every push finishes at least one issue, closed by hand once the push's runs are clean ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)). It carries one whole group: the group's first issue, every open issue whose fix goes through code the first issue's fix changes, and as many more of the run's open issues as it can safely hold. No label, subclause or clause bounds the group; it is sized by tracing, as below. Every issue filed for a finding since the last push went out goes in it first, and every finding made while it is worked on is fixed in it too, with no issue filed, whatever code either fix goes through ([a-finding-goes-in-the-first-push-that-can-take-it](a-finding-goes-in-the-first-push-that-can-take-it.md)). An issue of the group labelled `needs decision`, or carrying a label the run skips, stays out of the push, and so does one found partway to need a decision: it is labelled and the push goes without it. An issue found holding more than one problem has all of them fixed in the push, save one that needs a decision ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)).

Each issue's work goes in commits of its own, each naming it with `Refs #N`, and each finding's fix in commits of its own that name no issue, so that a failure in the run can be traced to the commit that caused it. The push goes as soon as every issue of the group and every finding made so far has its fix and its tests written. At most that one group's changes stay unpushed in the tree, and the next push goes only once `.claude/scripts/judge_run.py` has judged this one's runs.

**Why:** CI checks a push at its head, so the push is what lands on `main` checked. A string of pushes that each work on an issue and none finishes it leaves an issue half fixed on `main`, its cases never tested together as [fixing-a-problem-in-full](fixing-a-problem-in-full.md) asks, and the open issue list stops saying what is still wrong. Checking a group's issues together costs one long CI run for the group rather than one for each issue, so the more issues a group safely holds, the fewer runs the open list takes. The price is that a red run holds every issue of the group open until its fix's runs are clean, and the more a push holds, the longer the cause takes to find; commits kept to one issue each keep that search short.

Every group is sized by tracing, in every form of autopilot and for every kind of issue. Grouping by subclause or shared code left most `dead code` issues alone in their pushes, each costing a full CI run, and a fixed cap on issues per group measured nothing: of the first six dead-code pushes the largest (8 issues, 184 definitions, six files deleted) came back clean, and the one red run was a two-issue push whose deletion left a function deltahdl still runs with a branch no test reached. What makes a push risky or slow is what its fixes touch, not how many issues it holds. So before choosing, the run's open issues are traced in list order and each is added while the group stays cheap and safe:

- one whose fix changes no code deltahdl runs joins freely: it removes definitions only tests use, those tests deleted or switched to a function deltahdl calls, or touches only scripts or prose;
- one whose fix edits code deltahdl still runs, or needs new tests that run a design, weighs heavily;
- one sharing source or test files with the group is preferred, since one local build covers them;
- after a clean run the next group may grow, and after a red one it shrinks;
- findings count toward what the push holds, and when they make it too large, the group's listed issues whose work has not begun go back to the list, never the findings.

The run's open issues are those its form lists. A form that lists one clause at a time is traced on into the clauses it lists next, save one with an open Reconcile issue, and a run on one named issue chooses from the open issues carrying that issue's labels, clause labels aside.

Each group's issues and the reason for its size are written in `push_state.md` and told to the user when the group starts. Under a looping form the group is not recorded with `autopilot.py group`, whose end check would stop the loop once it closes. The user chose this sizing for `dead code` issues in place of a fixed cap, and on 2026-12-15 extended it to every form of autopilot.

Three kinds of push may finish nothing:

- the fix for a red run of the session's own push, which goes in a push of its own with any finding filed while the run was awaited or made while fixing it; it does finish every issue the red push meant to finish, and those close once its own runs are clean;
- the fixes of findings when no group is left to carry them, as at the end of a run or during a survey;
- a change the user asks for directly. It has no exemption from the rule on red runs: what it breaks is part of the same work and is fixed before any other.

**How to apply:** Before starting an issue's work, check whether it holds one problem, and plan the fix of each when it holds more. Work the group's issues one after another, each in commits of its own naming it with `Refs #N` on its own line, and push once the last of them has its fix and tests; each commit message says which issue it finishes. Every finding made before the push goes out rides in it, and the push waits for its fix and tests; one made after that is filed and goes first in the next ([a-finding-goes-in-the-first-push-that-can-take-it](a-finding-goes-in-the-first-push-that-can-take-it.md)). After the runs, close each finished issue per [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md).
