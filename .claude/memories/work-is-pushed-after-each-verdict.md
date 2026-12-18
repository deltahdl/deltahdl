---
name: work-is-pushed-after-each-verdict
description: "Finished commits go to main as soon as the last push's run is judged: a push need not close an issue or carry a whole group of them. The next push still waits for that verdict and first fixes every failure it lists as stopping a push: everything but the integration and e2e gates' errors, older unit gaps and what an open 'needs decision' issue names."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-18T12:00:00.000Z
---

# Work is pushed after each verdict

Once `.claude/scripts/judge_run.py` has judged the last push's run, every commit made since is pushed to `main`; nothing is built here, so CI's run is the first build of each ([verifying-through-ci](verifying-through-ci.md)). A push need not finish an issue or carry a whole group of issues: an issue's work may go out over several pushes, and it closes once a clean run shows its own problem solved and its tests passing ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)).

Two things are kept. The next push waits for the last one's verdict, never going out while that run is unjudged. And when the verdict is red, the failures it lists are the next push's work before anything else goes out: each is fixed and named in the message of the commit that fixes it, written as the verdict writes it, and `guard_bash.py` refuses a push to `main` that changes anything under `src/`, `test/src/` or `lib/cpp/` and leaves one unnamed. A push whose commits change none of them, such as a workflow, hook, script or prose change, is not held by the verdict. A failure a push caused is that push's own to mend.

What stops a push is every failure a run shows, save three kinds: the errors of `assert-coverage-integration-tests` and `assert-coverage-e2e-tests`, the unit gate's gaps on lines no push since its last measurement added (the open `assert-coverage-unit-tests` issues hold those), and a failure an open issue labelled `needs decision` names, which no push can mend until the user decides. So the findings of `assert-cpp-definition-is-used-in-src` and a job that failed in each of main's last five runs stop a push, though neither keeps an issue open ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)). `judge_run.py` writes that list to the `stops` of `judge_run.json`, names beside each any open issue that lists it, and that issue joins the push that fixes it with `Refs #N`.

Each issue's work still goes in commits of its own naming it with `Refs #N`, and each finding's fix in commits of its own naming no issue, so a failure can be traced to the commit that caused it. Findings are fixed as they are made ([a-finding-goes-in-the-first-push-that-can-take-it](a-finding-goes-in-the-first-push-that-can-take-it.md)). What to work next is chosen by tracing, as before: the first listed issue, then each listed issue whose fix goes through code already in hand or shares its files, then the rest in list order.

**Why:** On 2026-12-18 the user also said the push check belongs to deltahdl's own paths, `src/`, `test/src/` and `lib/cpp/`, after a workflow change could not go out behind a verdict it had nothing to do with. The same day the user asked that every failure stop a push except the integration and e2e gates' errors, chose to keep the older unit gaps out (20,670 of them across 4,110 functions), and pointed out that a finding waiting on their decision cannot be fixed. On 2026-12-17 the old rule, that every push carries one whole group of issues and finishes each, had held 76 commits and 44 changed files on one laptop for a day, because each finding joined the group and pushed its end further off. The user asked for work to go out after each verdict instead, so that it is safe off the machine, while still waiting for each verdict and still mending what a push breaks before going further.

**How to apply:** When a verdict comes in, close what it shows finished, then push every commit made since; if it was red, push nothing but the fixes of its failures first. Start `judge_run.py` on the new push in the background as the turn's last call.
