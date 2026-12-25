---
name: closing-an-issue-once-its-run-is-clean
description: "An issue is closed by hand as soon as CI shows its own problem solved, and only its own problem holds it open; judge_run.py decides whether a run is clean and the closing rules the hook shows give the steps."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-12-24T03:20:53.000Z
---

# Closing an issue once its run is clean

An issue is closed by hand as soon as CI has shown the problem it holds solved, and not before. `.claude/scripts/judge_run.py` decides whether a run is clean, and the rules shown at `gh issue close` give the steps. This note holds what neither says:

- A run that a later push cancelled closes nothing, whatever its finished jobs showed: the issue waits for the first whole run that holds its commits, whichever push started it. Nor does one that a failed job of its own cancelled while other jobs were still going, which `judge_run.py` calls CUT SHORT; when every other job had ended by then, the run counts as whole.
- Only its own problem holds an issue open. Work left once that problem is solved, such as the gaps a new gate reports, is another problem: it waits in the open issue that lists it, or is filed ([[finish-what-is-started]]). A closing condition in the body that names such work is cut when the issue is closed.
- An open issue found with its problem already shown solved is closed then and there, its comment naming the commits that solved it and the run that showed it.
- A red run whose every failure is on lines another open issue lists does not hold an issue whose own cases the run did check.
- When a second push had to mend the run, the closing comment names the commits of both.
- A closed issue whose test a later run shows failing is reopened, with a comment naming the run.

**Why:** Nothing is built on this machine ([[verifying-through-ci]]), so a fix stays a prediction until CI has run it, and an issue closed earlier says a problem is solved while `main` still gets it wrong. An issue kept open for another problem's work misleads the other way ([[one-indivisible-problem-per-issue]]).
