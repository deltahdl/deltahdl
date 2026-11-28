---
name: closing-an-issue-once-its-run-is-clean
description: "An issue a push finishes is closed by hand, its cases ticked, only once that push's runs are clean and every test it lists runs under its plain name; a red run leaves it open for the push that fixes the run."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-11-28T13:44:33.199Z
---

# Closing an issue once its run is clean

An issue is closed by hand, and its cases ticked, only after CI has shown its fix working. No commit closes an issue by keyword ([closing-keywords](closing-keywords.md)).

**Why:** Nothing is built or run before a push ([verifying-through-ci](verifying-through-ci.md)), so a fix is a prediction made by reading code until its run comes back, and about half the pushes that closed an issue by keyword failed a test of that very issue. A keyword closes the issue when the push lands, before any evidence, and nothing reopens it when the run then fails, so the open issue list goes on saying the problem is solved while `main` still gets it wrong, and the loop never offers it again. Closing after the run makes the issue's state follow the evidence. The error this leaves, an issue still open after its fix landed because a session ended before the run did, points the safe way: the next session finds the tests passing and closes it.

**How to apply:** After a push, wait for every run its head commit starts ([a-push-starts-a-run-per-workflow](a-push-starts-a-run-per-workflow.md)). The runs are clean when every job passed, `assert-coverage` excepted when its only gaps already have issues and none is a line the push added ([fixing-a-red-run](fixing-a-red-run.md)). Then, for each issue the push finished:

- check, in the tree at the pushed commit, that every test the issue lists is there under its plain name, with no `DISABLED_` prefix, since a disabled test passes by never running;
- rewrite the body through a guarded rewrite ([guarding-an-issue-body-rewrite](guarding-an-issue-body-rewrite.md)), ticking each case and adding what the fix did;
- run `gh issue close N --reason completed --comment "…"`, the comment naming each commit that fixed it and the run that showed it;
- read the state back with `gh issue view N --json state`.

When a run is red, every issue the push meant to finish stays open and unticked. The push that fixes the run ([fixing-a-red-run](fixing-a-red-run.md)) also finishes them, and they are closed once its own runs are clean, the comment naming the commits of both pushes. An issue already closed whose test a later run shows failing is reopened with `gh issue reopen N` and a comment naming the run.
