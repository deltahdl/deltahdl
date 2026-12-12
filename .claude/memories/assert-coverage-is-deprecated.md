---
name: assert-coverage-is-deprecated
description: The deprecated assert-coverage job was removed by #12999 and its open issues were re-used as unit-gate issues; while any issue labelled assert-coverage is open, a new problem takes it over instead of a fresh issue.
metadata:
  node_type: memory
  type: project
  originSessionId: f430e06e-aec1-4bb3-b858-baf4a8bd153d
  modified: 2026-12-12T02:11:32.618Z
---

# assert-coverage is deprecated

The user said on 2026-11-30 that the `assert-coverage` job is deprecated. #12999 removed it from `.github/workflows/deltahdl.yml` on 2026-12-11, together with the coverage site it published to GitHub Pages. The three tier gates (`assert-coverage-unit-tests`, `assert-coverage-integration-tests`, `assert-coverage-e2e-tests`) remain, and the five platform builds now wait on them ([[platform-builds-wait-on-the-coverage-gates]]).

**Why:** The tier gates judge the same coverage. #12999 records that `assert-coverage` caught nothing they miss beyond llvm-cov's best-instantiation count, which [[header-templates-are-covered-through-the-library]] no longer asks for. The one place the gates do not look, a `src/` header function that only `src/main.cpp` compiles, held four functions on 2026-12-11, all reached through `SimContext`'s inline constructor, and they were added to #12991, whose fix brings them into the library.

**How to apply:** #12999 re-used the open issues labelled `assert-coverage` for the gaps `assert-coverage-unit-tests` reports that no issue recorded yet: each got an `assert-coverage-unit-tests:` title, the `assert-coverage-unit-tests` label in place of `assert-coverage`, and a body listing its gaps. Should an issue labelled `assert-coverage` be open again, a new problem takes it over, with a new title, body and labels, in place of a fresh issue, preferring one that names the same source file. A red coverage gate is no reason to keep an issue open, which [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md) already allows for coverage gates.

**Enforced:** on 2026-12-09 a session filed #13003 as a fresh issue although the issue-rules reminder had just restated this rule. The user kept #13003 and asked for a mechanism that makes the rule impossible to skip. `.claude/hooks/guard_bash.py` refuses every command that would create an issue while any issue labelled `assert-coverage` is open: `gh issue create`, the same call started through `env`, `xargs`, an interpreter or a shell, and a `gh api` call that posts to `repos/…/issues` or runs a `createIssue` mutation. The refusal lists the open ones whose titles name a file the new issue names, or else the oldest, and it also refuses when gh cannot list them. Creating an issue becomes possible again once none is open, which the re-use on #12999 brought about. Per [rules-arrive-through-hooks](rules-arrive-through-hooks.md), a rule a hook can check is blocked rather than only shown.

**Retiring the job was settled:** #12999 was the one issue for removing the job, and it carried the `dead code` label alone, so it was worked without asking. The deprecation was the user's decision to retire the gate, so no 'needs decision' issue was opened for it ([[never-weakening-a-gate]]).

**Why:** on 2026-12-11 a session took the job's listing in [[never-weakening-a-gate]] to mean retiring it still needed the user's word. It wrote the question up on #5528, then moved it onto #12999, swapping `dead code` for `needs decision`. The label history showed `needs decision` taken off #12999 on 2026-11-30, the day of the deprecation, and `dead code` put on the next day. The user confirmed that and had #12999's title, body and label restored. #5528 went back to being an ordinary `assert-coverage` gap issue.
