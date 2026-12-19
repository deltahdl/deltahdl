---
name: assert-coverage-was-removed
description: The deprecated assert-coverage job was removed by #12999, its open issues were re-used as unit-gate issues, and its label was deleted along with the rule and hook that made new problems take those issues over.
metadata:
  node_type: memory
  type: project
  originSessionId: f430e06e-aec1-4bb3-b858-baf4a8bd153d
  modified: 2026-12-19T17:30:00.000Z
---

# assert-coverage was removed

The `assert-coverage` job is deprecated, and #12999 removed it from `.github/workflows/deltahdl.yml`, together with the coverage site it published to GitHub Pages. The three tier gates (`assert-coverage-unit-tests`, `assert-coverage-integration-tests`, `assert-coverage-e2e-tests`) remain, and the five platform builds wait on them ([[platform-builds-wait-on-the-coverage-gates]]).

**Why:** The tier gates judge the same coverage. #12999 records that `assert-coverage` caught nothing they miss beyond llvm-cov's best-instantiation count, which [[header-templates-are-covered-through-the-library]] no longer asks for. The one place the gates do not look is a `src/` header function that only `src/main.cpp` compiles; #12991 brings those functions into the library.

**The label is gone:** #12999 re-used the open `assert-coverage` issues for the unit gate's gaps, each with an `assert-coverage-unit-tests:` title and that gate's label. The `assert-coverage` label no longer exists, and neither does the rule that had a new problem take over one of its issues, nor the hook's refusal to create an issue while one was open.

**How to apply:** A coverage gap is worked through the open issue of its tier gate's report for its file, and one no open issue lists is filed and fixed as a finding ([[a-finding-goes-in-the-first-push-that-can-take-it]]). A red coverage gate is no reason to keep an issue open, which [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md) already allows for coverage gates.

**Retiring the job was settled:** the deprecation was the user's decision to retire the gate, so retiring it was never a question for a 'needs decision' issue ([[never-weakening-a-gate]]), and #12999, the one issue for removing the job, carries the `dead code` label alone.
