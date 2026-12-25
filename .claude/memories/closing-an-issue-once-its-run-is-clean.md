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

- A failed job cancels its run on purpose, so a run `judge_run.py` calls CUT SHORT still settles issues. The log of each cancelled job says which files it had checked and what it had reported. An issue is closed when the run shows its problem solved and those logs show every file its commits touch checked without a report. A report in such a log is a failure although the verdict does not list it, and an issue with a file no log shows checked waits for the next run.
- A run that a later push cancelled closes nothing: that push's run holds the same commits and is judged in its place.
- GitHub calls both kinds of run cancelled, the one a later push stopped and, since bf407f7c5 (2026-12-25, 08:14), the one of `deltahdl.yml` that a job of its own stopped by failing. So whether a run failed is read from the steps of its jobs, never from the run's conclusion, in a count of past runs as well.
- Only its own problem holds an issue open. Work left once that problem is solved, such as the gaps a new gate reports, is another problem: it waits in the open issue that lists it, or is filed ([[finish-what-is-started]]). A closing condition in the body that names such work is cut when the issue is closed.
- An open issue found with its problem already shown solved is closed then and there, its comment naming the commits that solved it and the run that showed it.
- A red run whose every failure is on lines another open issue lists does not hold an issue whose own cases the run did check.
- When a second push had to mend the run, the closing comment names the commits of both.
- A closed issue whose test a later run shows failing is reopened, with a comment naming the run.

**Why:** Only the targets a change touches are run on this machine ([[verifying-through-ci]]), so whether a fix breaks nothing else stays a prediction until CI has run it, and an issue closed earlier says a problem is solved while `main` still gets it wrong. Cancelling saves the time of jobs whose result cannot make the run green; it does not undo what the others found, and waiting for a run with no cancelled job left finished issues open. An issue kept open for another problem's work misleads the other way ([[one-indivisible-problem-per-issue]]).
