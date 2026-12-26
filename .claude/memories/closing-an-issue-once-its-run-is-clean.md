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

- When one shard of a split job fails, GitHub stops the other shards of that job, unless its matrix sets `fail-fast: false`, and nothing else: the rest of the run goes on and is judged as usual. The log of a stopped shard says which files it had checked by then and what it had reported.
- A run that a later push cancelled closes nothing: that push's run holds the same commits and is judged in its place.
- On 2026-12-25, from bf407f7c5 (08:14) until that evening, a failed job of `deltahdl.yml` cancelled its whole run. The user had that taken out, and no job is given it back unasked. GitHub calls those runs cancelled, like the ones a later push stopped, so a count of past runs reads the steps of their jobs, never the run's conclusion.
- Only its own problem holds an issue open. Work left once that problem is solved, such as the gaps a new gate reports, is another problem: it waits in the open issue that lists it, or is filed ([[finish-what-is-started]]). A closing condition in the body that names such work is cut when the issue is closed.
- An open issue found with its problem already shown solved is closed then and there, its comment naming the commits that solved it and the run that showed it.
- A red run whose every failure is on lines another open issue lists does not hold an issue whose own cases the run did check.
- When a second push had to mend the run, the closing comment names the commits of both.
- A closed issue whose test a later run shows failing is reopened, with a comment naming the run.

**Why:** Only the targets a change touches are run on this machine ([[verifying-through-ci]]), so whether a fix breaks nothing else stays a prediction until CI has run it, and an issue closed earlier says a problem is solved while `main` still gets it wrong. An issue kept open for another problem's work misleads the other way ([[one-indivisible-problem-per-issue]]).
