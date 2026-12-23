---
name: ci-sharded-jobs-run-in-17-shards
description: "Every sharded job of deltahdl.yml runs in 17 shards, save the two clang-tidy lint jobs and the two assert-cpp-definition scans, which run in 14"
metadata:
  type: feedback
---

# CI sharded jobs run in 17 shards

In `.github/workflows/deltahdl.yml` every job with a `matrix.shard` list has 17 entries, except `lint-src-with-clang-tidy`, `lint-tests-with-clang-tidy`, `assert-cpp-definition-is-used-in-src-scan` and `assert-cpp-definition-is-used-in-lib-cpp-scan`, which have 14 each.

**Why:** The user set both numbers on 2026-12-23, the 14 of the two lint jobs first, the 17 of every other job later that day, and the 14 of the two scans when they took the wait off them, without giving a reason.

**How to apply:** A new sharded job, or one that is split into shards, takes 17. Each step works its slice out from `strategy.job-total`, so only the list changes. A sharded job's numbers start at `00`, those of the two definition scans at `01`. The parked jobs in `deltahdl.yml.bak` are not part of this. The order the jobs wait in is [[ci-jobs-wait-only-on-what-they-read]].
