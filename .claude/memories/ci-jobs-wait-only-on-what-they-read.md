---
name: ci-jobs-wait-only-on-what-they-read
description: "In deltahdl.yml a job names another in `needs` only to read its artifact or output; prune-ccache alone waits for order, on every job that saves a cache it prunes"
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-19T00:00:00.000Z
---

# CI jobs wait only on what they read

In `.github/workflows/deltahdl.yml` a job lists another under `needs` only when it downloads that job's artifact or reads its output. A lint, dead-code or tier job never holds a build or a test back. `prune-ccache` is the one exception: it deletes superseded cache entries, so it waits for every job that saves one, and names each of them that no other job it names already waits on.

**Why:** On 2026-12-19 the user asked for every unnecessary `needs` to go, after jobs had been chained lint, dead-code scan, build, test on 2026-12-17 and 2026-12-18. Unchained jobs start at once, and a run shows its lint, dead-code and test failures together instead of one kind per push.

**How to apply:**

- Before adding a `needs`, find the `download-artifact` step or the `needs.<job>.outputs` expression that uses it; with neither, leave it out.
- When a job stops reading another's artifact, drop the `needs` and any `needs.<job>.result` in its `if`.
- A new job that saves a `ccache-build-`, `ctcache-`, `unit-results-` or definition cache joins `prune-ccache`'s list.
- A failed build still skips the tests that read it ([[a-skipped-test-job-shows-nothing]]).
