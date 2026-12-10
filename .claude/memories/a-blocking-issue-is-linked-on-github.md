---
name: a-blocking-issue-is-linked-on-github
description: "When one issue holds others up, link each held issue to it with GitHub's blocked-by relation as soon as that is known, so the blocking shows on GitHub and not only in what Claude says."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-10T15:20:00.000Z
  originSessionId: dca5b477-160a-4bf3-977f-99df9161fdf5
---

# A blocking issue is linked on GitHub

When one issue holds others up, every issue it holds is linked to it with GitHub's blocked-by relation the moment that is known. An example is a 'needs decision' issue whose red lint keeps CI from running the tests that other pushed fixes wait on. The blocking issue's body or a comment also says what it blocks and why.

**Why:** On 2026-12-10 I told the user that #9314 was blocking everything else, and they asked why nothing on GitHub said so. Nothing did: there was no blocked-by link, and the body said only that the test lint stays red. A claim of blocking that lives only in a chat answer cannot be checked by the user and is lost with the session.

**How to apply:** Link with `gh api -X POST repos/deltahdl/deltahdl/issues/<held>/dependencies/blocked_by -F issue_id=<blocking issue's id>`, where the id comes from `gh api repos/deltahdl/deltahdl/issues/<blocking> -q .id`. Read the result back with `gh api repos/deltahdl/deltahdl/issues/<blocking>/dependencies/blocking`. Take a link off with `-X DELETE .../dependencies/blocked_by/<id>` once the block is gone.

The autopilot Stop hook reads these links too. When every issue left in its list is blocked by an open issue labelled 'needs decision' or a skipped label, it lets the turn end with nothing running, so no watcher has to run just to hold the turn open. The user asked for this on 2026-12-10, after asking why background tasks were running while nothing could be done.

Related: [[research-lives-in-issues]], [[one-question-at-a-time]].
