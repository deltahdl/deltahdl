---
name: a-skipped-job-skips-every-default-job-below-it
description: "In GitHub Actions a job whose if has no status function is skipped when any job anywhere above it was skipped or failed, not only its direct needs; jobs below a test-<name> job in deltahdl.yml carry !cancelled() && !failure() instead."
metadata:
  node_type: memory
  type: project
  originSessionId: 70d70959-46d0-4600-a39e-1a177cecb9d5
  modified: 2026-11-29T14:46:52.666Z
---

# A skipped job skips every default job below it

A job whose `if:` names no status function (`success()`, `failure()`, `cancelled()`, `always()`) gets an implicit `success()`. That check covers every job above it in the `needs` graph, not only its direct needs. One skipped or failed ancestor skips it, even when every job it lists in `needs` succeeded.

**Why:** `deltahdl.yml` shows it. `assert-coverage` is skipped with all four of its direct needs green whenever `clang-tidy-test` or `assert-unit-tests-are-unit-tests` fails further up the chain. A `test-<name>` job, which is skipped when its code already passed, would therefore skip `assert-coverage`, every build and the release below it.

**How to apply:**

- Every job with a `test-<name>` job above it carries a status function. Where it had the default, it gets `${{ !cancelled() && !failure() }}`. That still stops it on any failure above it and lets skipped jobs through. `failure()` is true when any ancestor failed.
- A job with a condition of its own, such as `!cancelled() && needs.X.result == 'success'`, keeps it. Such a condition deliberately lets some failures above the job through, so `!failure()` must not be added to it.
- A skip of a test job means either a recorded pass or a failure above it. A job below one tells them apart as [script-tests-run-only-on-untested-code](script-tests-run-only-on-untested-code.md) describes.
