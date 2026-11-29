---
name: fixing-a-red-run
description: "When the run a session's push starts goes red, that session fixes it, whether the push broke something or inherited the break."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 4b8a993c-534c-43f4-83e5-0185606256e0
  modified: 2026-11-28T14:38:24.319Z
---

# Fixing a red run after a push

When the CI run a push starts goes red, the session that pushed fixes it, whether the push caused the failure or inherited it from an earlier commit. What sets the rule off is a push's own run going red, not a red run the session merely comes across.

**Why:** A change is unverified until the jobs that build and test have actually run, and a conclusion of `failure` reads the same whether the change broke something or inherited a break. A skipped job reports neither pass nor fail. So an inherited failure hides the change's own result for as long as it stands, and the session that pushed is the one whose change is left unverified.

**How to apply:** Once the push's run has completed, `gh run view --log-failed` tells a break the change caused from one it inherited ([reading-a-ci-run](reading-a-ci-run.md)). Fix both kinds. Before writing the fix, read every failing test's expected and actual values and trace each through the code to the line that produced the actual value, so the fix accounts for all of them: a fix guessed from one failure leaves the others red for another push. A failing `sv-tests-coverage` job in `.github/workflows/deltahdl.yml` is no exception. The coverage gates are the exception: `assert-coverage` and the two legs of `assert-coverage-of-each-tier`, `assert-coverage-of-the-unit-tier` and `assert-coverage-of-the-integration-tier`. Each files its gaps under issues whose titles begin with its own name and that carry its own label, so a run whose only failed jobs are coverage gates holds nothing up unless the push's own change left new code that a gate reports. A gap with no issue yet gets one per file, except in `src/elaborator`, `src/parser`, `src/synthesizer` and `src/preprocessor`, which have one issue per directory. A leg that fails on its own check, the totals llvm-cov reports disagreeing with the ones its script counts, or a report with no file or no function in the tier, is a red run like any other and is fixed. The fix goes in a push of its own, before the next piece of work. Pushed together, a second red run could not say whether the fix or the new work broke it.
