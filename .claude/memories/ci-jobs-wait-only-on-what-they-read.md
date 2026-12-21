---
name: ci-jobs-wait-only-on-what-they-read
description: "In deltahdl.yml a job names another in `needs` only to read its artifact or output; seven wait for order: prune-ccache, on every job that saves a cache it prunes, lint-tests-with-clang-tidy, on the unit tests, the lib/cpp definition scan, on lint-tests-with-clang-tidy, the integration test build, on the unit test build, and each tier's test run (unit, integration, supplemental e2e), on that tier's assert-...-are-...-tests job"
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-20T00:00:00.000Z
---

# CI jobs wait only on what they read

In `.github/workflows/deltahdl.yml` a job lists another under `needs` only when it downloads that job's artifact or reads its output. A lint, dead-code or tier job never holds a build or a test back, save the three tier jobs below. Seven jobs are exceptions. `prune-ccache` deletes superseded cache entries, so it waits for every job that saves one, and names each of them that no other job it names already waits on. `lint-tests-with-clang-tidy` waits for `run-unit-tests-for-coverage` by the user's choice of 2026-12-20, and its `if: ${{ !cancelled() }}` starts it whether that job, or one before it, passed, failed or was skipped. The 17 shards of `assert-cpp-definition-is-used-in-lib-cpp-scan` wait for `lint-tests-with-clang-tidy`, by the user's choice of the same day, and run whatever its result: they and the `-report` job that merges their scans each carry the same `if`, because GitHub skips a job without one when any job further up its chain failed. By the user's choice of 2026-12-20 four more wait without an `if`, so each runs only once what it waits for passed: `build-integration-tests-for-coverage` waits for `build-unit-tests-for-coverage`; `run-unit-tests-for-coverage` waits for `assert-unit-tests-are-unit-tests`, `run-integration-tests-for-coverage` for `assert-integration-tests-are-integration-tests`, and `run-supplemental-e2e-tests-for-coverage` for `assert-supplemental-e2e-tests-are-e2e-tests`, so no tier's tests run until each is shown to belong to its tier.

**Why:** On 2026-12-19 the user asked for every unnecessary `needs` to go, after jobs had been chained lint, dead-code scan, build, test on 2026-12-17 and 2026-12-18. Unchained jobs start at once, and a run shows its lint, dead-code and test failures together instead of one kind per push.

**How to apply:**

- Before adding a `needs`, find the `download-artifact` step or the `needs.<job>.outputs` expression that uses it; with neither, leave it out, unless the user asks for the order.
- When a job stops reading another's artifact, drop the `needs` and any `needs.<job>.result` in its `if`.
- A new job that saves a `ccache-build-`, `ctcache-`, `unit-results-` or definition cache joins `prune-ccache`'s list.
- A failed build still skips the tests that read it ([[a-skipped-test-job-shows-nothing]]).
