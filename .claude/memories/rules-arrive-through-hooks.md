---
name: rules-arrive-through-hooks
description: "Every working rule reaches the session through a hook at the moment it applies: a rule a script can check is blocked (save the citation checks, which by the user's choice run only on the message of a commit changing src/, lib/cpp/ or test/src/), and every other rule's text is shown at its commit, push, gh issue command, first edit of a file, background command or compaction; no rule is left to memory or to a timed reminder, though one continue reminder is kept while autopilot is on."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-12T17:00:20.581Z
---

# Rules arrive through hooks

The rules the work keeps needing are delivered by the hooks in `.claude/settings.json`, every time the action they govern happens:

- **A rule a script can check is enforced.** `.claude/hooks/guard_bash.py` blocks a commit or push whose message closes an issue by keyword or names one without a `Refs #N` line, or whose change adds a comment, leaves a C++ file unformatted or takes one past 1000 lines, and any `gh` command that names a short SHA. Every change to `src/`, `test/src/` or `lib/cpp/` needs a declaration made with `lrm.py work`, naming clauses shown whole. Until one exists, `guard_edit.py` refuses the edit and `guard_bash.py` refuses a shell write there, and a commit touching those paths must cite every declared clause ([[every-change-is-held-against-the-lrm]]). `.claude/hooks/guard_task.py` says to delete each task once it is marked completed, and won't let the turn end while a completed task is still in the list ([[a-finished-task-is-deleted]]). The citation rules are the one exception (#9312). A script could check them anywhere, but their checks run only on the message of a commit that changes `src/`, `lib/cpp/` or `test/src/`. Answers and issue text go unchecked ([[lrm-source-of-truth]]).
- **Every other rule's text is shown at its moment.** The commit rules come at each commit and push; the issue rules at `gh issue create`, `edit`, `comment`, `reopen` and the first `view` of each issue; the closing rules at `gh issue close`; the test and source rules at the first write to each file under `test/src/` and `src/`, again after each compaction; the waiting rules after each background command; the loop text, `<scratchpad>/push_state.md` and the citation rules after a compaction; and the loop itself through the Stop hook while autopilot is on.
- **No rule is attached to the user's messages.** A copy attached to every message stays in the session's text and piles up (#5576), so a rule's text goes with the action it governs, never with each message.
- **A push's runs are judged by a script.** `.claude/scripts/judge_run.py` waits for them, judges them by [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md), and prints the closing or red-run steps.

**Why:** A memory is read only when recall finds it, even one in the always-loaded index, and a timed reminder arrives only between turns, so neither reaches a commit made in the middle of a long turn. A hook runs at the action itself, and a script's check, such as the watcher's 40-character SHA check, is what makes a rule hold.

**How to apply:** When a rule arises, put it where it applies: into a blocking check in the hook for its moment when a script can decide it, and otherwise into the text that hook shows (`.claude/hooks/rules.py`). A memory may record the decision and its reason, but never stands in for the hook. A change to a hook carries its tests in `.claude/test/hooks/`, unit, integration or end-to-end, which `.github/workflows/claude_hooks.yml` runs on every push that touches them and fails below 100% line and branch coverage (#13068). Rules go in no reminder cron. One recurring cron is kept all the same while autopilot is on, and only to make the session continue: when a response breaks off, as an API error does, no Stop hook runs, and the session would sit idle until someone returns. Only a timed prompt arriving while the session is idle starts it again, so while autopilot is on the session keeps one recurring job that says to carry on with the work in hand, and stopping autopilot deletes it ([[a-continue-reminder-runs-only-with-autopilot]]).
