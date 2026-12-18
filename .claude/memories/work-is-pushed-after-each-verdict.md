---
name: work-is-pushed-after-each-verdict
description: "Finished commits go to main as soon as the last push's run is judged: a push need not close an issue or carry a whole group of them. The next push still waits for that verdict, and when it is red the next push fixes every failure it lists before any other work goes out."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-17T12:00:00.000Z
---

# Work is pushed after each verdict

Once `.claude/scripts/judge_run.py` has judged the last push's run, every commit made since whose local build and tests pass ([verifying-through-ci](verifying-through-ci.md)) is pushed to `main`. A push need not finish an issue or carry a whole group of issues: an issue's work may go out over several pushes, and it closes once a clean run shows its own problem solved and its tests passing ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)).

Two things are kept. The next push waits for the last one's verdict, never going out while that run is unjudged. And when the verdict is red, the failures it lists are the next push's work before anything else goes out: each is fixed and named in the message of the commit that fixes it, written as the verdict writes it, and `guard_bash.py` refuses a push to `main` that leaves one unnamed. A failure a push caused is that push's own to mend.

Each issue's work still goes in commits of its own naming it with `Refs #N`, and each finding's fix in commits of its own naming no issue, so a failure can be traced to the commit that caused it. Findings are fixed as they are made ([a-finding-goes-in-the-first-push-that-can-take-it](a-finding-goes-in-the-first-push-that-can-take-it.md)). What to work next is chosen by tracing, as before: the first listed issue, then each listed issue whose fix goes through code already in hand or shares its files, then the rest in list order.

**Why:** On 2026-12-17 the old rule, that every push carries one whole group of issues and finishes each, had held 76 commits and 44 changed files on one laptop for a day, because each finding joined the group and pushed its end further off. The user asked for work to go out after each verdict instead, so that it is safe off the machine, while still waiting for each verdict and still mending what a push breaks before going further.

**How to apply:** When a verdict comes in, close what it shows finished, then push every commit made since that passes locally; if it was red, push nothing but the fixes of its failures first. Start `judge_run.py` on the new push in the background as the turn's last call.
