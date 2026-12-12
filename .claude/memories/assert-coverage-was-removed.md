---
name: assert-coverage-was-removed
description: The deprecated assert-coverage job was removed by #12999, its open issues were re-used as unit-gate issues, and its label was deleted along with the rule and hook that made new problems take those issues over; issues are filed fresh.
metadata:
  node_type: memory
  type: project
  originSessionId: f430e06e-aec1-4bb3-b858-baf4a8bd153d
  modified: 2026-12-12T02:25:10.348Z
---

# assert-coverage was removed

The user said on 2026-11-30 that the `assert-coverage` job is deprecated. #12999 removed it from `.github/workflows/deltahdl.yml` on 2026-12-11, together with the coverage site it published to GitHub Pages. The three tier gates (`assert-coverage-unit-tests`, `assert-coverage-integration-tests`, `assert-coverage-e2e-tests`) remain, and the five platform builds now wait on them ([[platform-builds-wait-on-the-coverage-gates]]).

**Why:** The tier gates judge the same coverage. #12999 records that `assert-coverage` caught nothing they miss beyond llvm-cov's best-instantiation count, which [[header-templates-are-covered-through-the-library]] no longer asks for. The one place the gates do not look, a `src/` header function that only `src/main.cpp` compiles, held four functions on 2026-12-11, all reached through `SimContext`'s inline constructor, and they were added to #12991, whose fix brings them into the library.

**The label is gone:** while the job was deprecated, a new problem took over an open issue labelled `assert-coverage` in place of a fresh issue, and `.claude/hooks/guard_bash.py` refused to create any issue while one was open (added after #13003 was filed fresh on 2026-12-09). #12999 re-used all 87 open ones for the unit gate's gaps, each with an `assert-coverage-unit-tests:` title and that gate's label. On 2026-12-11 the user then had the `assert-coverage` label deleted, and with it the takeover rule in `.claude/hooks/rules.py` and the hook's refusal.

**How to apply:** A new problem gets a fresh issue, labelled as [[issues-carry-a-standard-and-a-clause-label]] says. A coverage gap goes on the issue of its tier gate's report for its file, and a red coverage gate is no reason to keep an issue open, which [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md) already allows for coverage gates.

**Retiring the job was settled:** #12999 was the one issue for removing the job, and it carried the `dead code` label alone, so it was worked without asking. The deprecation was the user's decision to retire the gate, so no 'needs decision' issue was opened for it ([[never-weakening-a-gate]]). On 2026-12-11 a session had taken the job's listing in [[never-weakening-a-gate]] to mean retiring it still needed the user's word, moving the question from #5528 onto #12999 and swapping `dead code` for `needs decision`; the label history showed `needs decision` taken off #12999 on the day of the deprecation, and the user had #12999's title, body and label restored.
