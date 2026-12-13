---
name: closing-an-issue-once-its-run-is-clean
description: "An issue is closed by hand, its cases ticked, as soon as CI shows its own problem solved: the finishing push's runs clean, a coverage gate counting as clean unless it reports a line the push added or fails its own check, assert-cpp-definition-is-used allowed to fail, and tests skipped behind only those counting as a success, and every test it lists under its plain name. A red run keeps it open; work that belongs to another problem never does."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 7185dab7-66d2-4db8-afc7-88db6a3bea7a
  modified: 2026-12-12T16:58:40.134Z
---

# Closing an issue once its run is clean

An issue is closed by hand, and its cases ticked, as soon as CI has shown the problem it holds solved, and not before. No commit closes an issue by keyword.

**Why:** A local run checks only the targets built for it ([verifying-through-ci](verifying-through-ci.md)), so a fix stays a prediction until CI's run over all of deltahdl comes back, and a push often fails a test of the very issue it fixes. A keyword closes the issue when the push lands, before any evidence, and nothing reopens it when the run then fails, so the open issue list goes on saying the problem is solved while `main` still gets it wrong, and the loop never offers it again. Closing after the run makes the issue's state follow the evidence. The error this leaves, an issue still open after its fix landed because a session ended before the run did, points the safe way: the next session finds the tests passing and closes it. An issue holds one problem ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)), so once CI shows that problem solved the issue holds nothing more. Kept open for work that belongs to another problem, it tells the tracker a solved problem is unsolved, its title no longer says what is left, and that other work is recorded nowhere under its own name.

**How to apply:** After a push, wait for every run its head commit starts; `.claude/scripts/judge_run.py` waits for them and judges them by this rule, matching each coverage gap against the lines the push added and treating a job that failed in each of main's last five runs as already failing. The runs are clean when every job passed, with two allowances. The coverage gates `assert-coverage-unit-tests`, `assert-coverage-integration-tests` and `assert-coverage-e2e-tests` may fail, and still count as clean unless one reports a line the push added or fails its own check. `assert-cpp-definition-is-used` may fail. A run whose only failures are those four is a success, so the test jobs the five platform builds hold back behind the gates may be skipped and the judge still says CLEAN. Any other excused failure, such as a job that failed in each of main's last five runs, does not reach a test job: a unit, integration, e2e, sv-tests or pytest job skipped behind it, or any test job that failed, makes the judge say TESTS DID NOT PASS ([[a-skipped-test-job-shows-nothing]]). A case that sits only in a platform job skipped behind those four holds nothing open: the issue closes on the CLEAN run like any other, and is reopened if a later run of that job shows the case failing ([[platform-builds-wait-on-the-coverage-gates]]). A gap a gate reports that has no issue yet is filed under one of its own, but filing it never holds up the closing of another issue. Then, for each issue the push finished:

- check, in the tree at the pushed commit, that every test the issue lists is there under its plain name, with no `DISABLED_` prefix, since a disabled test passes by never running;
- rewrite the body, ticking each case and adding what the fix did;
- run `gh issue close N --reason completed --comment "…"`, the comment naming each commit that fixed it and the run that showed it;
- read the state back with `gh issue view N --json state`.

Only its own problem holds an issue open. Work left once that problem is solved, such as filing the gaps a new gate reports, is another problem. It goes on the issue of that problem, filed if there is none, and a closing condition in the body that names such work is cut when the issue is closed. An open issue found with its problem already shown solved is closed then and there, its comment naming the commits that solved it and the run that showed it.

When a run is red because of the issue's own problem, or when a job that would show its cases solved failed or was skipped behind a failure other than those four, every issue the push meant to finish stays open and unticked. The push that fixes the run also finishes them, and they are closed once its own runs are clean, the comment naming the commits of both pushes. A red run whose every failure is on lines another open issue already lists does not hold an issue whose own cases the run did check; that issue closes on the run. An issue already closed whose test a later run shows failing is reopened with `gh issue reopen N` and a comment naming the run. No rule gates anything on the platform builds, so an issue held open only for its cases inside platform jobs skipped behind those four is closed on the CLEAN run.
