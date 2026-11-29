---
name: closing-an-issue-once-its-run-is-clean
description: "An issue is closed by hand, its cases ticked, as soon as CI shows its own problem solved: the finishing push's runs clean, a coverage gate counting as clean unless it reports a line the push added or fails its own check, and every test it lists under its plain name. A red run keeps it open; work that belongs to another problem never does."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-11-29T19:00:52.725Z
---

# Closing an issue once its run is clean

An issue is closed by hand, and its cases ticked, as soon as CI has shown the problem it holds solved, and not before. No commit closes an issue by keyword ([closing-keywords](closing-keywords.md)).

**Why:** Nothing is built or run before a push ([verifying-through-ci](verifying-through-ci.md)), so a fix is a prediction made by reading code until its run comes back, and about half the pushes that closed an issue by keyword failed a test of that very issue. A keyword closes the issue when the push lands, before any evidence, and nothing reopens it when the run then fails, so the open issue list goes on saying the problem is solved while `main` still gets it wrong, and the loop never offers it again. Closing after the run makes the issue's state follow the evidence. The error this leaves, an issue still open after its fix landed because a session ended before the run did, points the safe way: the next session finds the tests passing and closes it. An issue holds one problem ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)), so once CI shows that problem solved the issue holds nothing more. Kept open for work that belongs to another problem, it tells the tracker a solved problem is unsolved, its title no longer says what is left, and that other work is recorded nowhere under its own name.

**How to apply:** After a push, wait for every run its head commit starts ([a-push-starts-a-run-per-workflow](a-push-starts-a-run-per-workflow.md)). The runs are clean when every job passed, with one allowance for the coverage gates `assert-coverage`, `assert-coverage-unit-tests`, `assert-coverage-integration-tests` and `assert-coverage-e2e-tests`. A failed coverage gate still counts as clean unless it reports a line the push added or, for a tier job, fails its own check ([fixing-a-red-run](fixing-a-red-run.md)). A gap a gate reports that has no issue yet is filed under one of its own, but filing it never holds up the closing of another issue. Then, for each issue the push finished:

- check, in the tree at the pushed commit, that every test the issue lists is there under its plain name, with no `DISABLED_` prefix, since a disabled test passes by never running;
- rewrite the body through a guarded rewrite ([guarding-an-issue-body-rewrite](guarding-an-issue-body-rewrite.md)), ticking each case and adding what the fix did;
- run `gh issue close N --reason completed --comment "…"`, the comment naming each commit that fixed it and the run that showed it;
- read the state back with `gh issue view N --json state`.

Only its own problem holds an issue open. Work left once that problem is solved, such as filing the gaps a new gate reports, is another problem. It goes on the issue of that problem, filed if there is none, and a closing condition in the body that names such work is cut when the issue is closed. An open issue found with its problem already shown solved is closed then and there, its comment naming the commits that solved it and the run that showed it.

When a run is red, every issue the push meant to finish stays open and unticked. The push that fixes the run ([fixing-a-red-run](fixing-a-red-run.md)) also finishes them, and they are closed once its own runs are clean, the comment naming the commits of both pushes. An issue already closed whose test a later run shows failing is reopened with `gh issue reopen N` and a comment naming the run.
