---
name: a-push-closes-at-least-one-issue
description: "Every push finishes one issue, together with the issues whose fixes edit the same function, each closed once the push's runs are judged clean; it goes as soon as the issue's tests are written, at most one push's changes stay unpushed, and the next push waits for the verdict; an issue holding more than one problem is split first; only a red-run fix or a change the user asks for may finish none."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-11-28T13:44:40.555Z
---

# A push closes at least one issue

Every push finishes at least one issue, closed by hand once the push's runs are clean ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)). It carries that issue together with the issues whose fixes edit the same function, and nothing else: an issue whose fix lies elsewhere waits for a push of its own. An issue found holding more than one problem is split, before its work starts or partway through, whenever that is found ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)).

A push carries one commit or several, as the session chooses. A commit may finish an issue or only move one forward; it is the push, taken as a whole, that has to finish at least one. It goes as soon as its issue's tests are written. At most that one push's changes stay unpushed in the tree, and the next push goes only once `.claude/scripts/judge_run.py` has judged this one's runs.

**Why:** CI checks a push at its head, so the push is what lands on `main` checked. A string of pushes that each work on an issue and none finishes it leaves an issue half fixed on `main`, its cases never tested together as [fixing-a-problem-in-full](fixing-a-problem-in-full.md) asks, and the open issue list stops saying what is still wrong. Inside one push that risk does not arise, since all its commits land and are checked together. Pushing a whole group at once let changes for about ten issues pile up unpushed; splitting them into pushes by hand caused several of a night's red runs, and twenty of its thirty pushes went red, so runs are saved by fewer red runs, not by bigger pushes.

Two kinds of push may finish nothing:

- the fix for a red run of the session's own push, which goes in a push of its own; it does finish every issue the red push meant to finish, and those close once its own runs are clean;
- a change the user asks for directly.

**How to apply:** Before starting an issue's work, check that it holds one problem, and split it when it holds more. Every commit of the push names each issue it works on with `Refs #N` on its own line, the one that finishes it included, and the commit message says which issues the push finishes. A finding related to the push's issues rides in that push, and any other is filed ([a-finding-joins-the-push-or-is-filed](a-finding-joins-the-push-or-is-filed.md)). After the runs, close each finished issue per [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md).
