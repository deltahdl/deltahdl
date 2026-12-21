---
name: ci-jobs-wait-only-on-what-they-read
description: "In deltahdl.yml a job names another in `needs` only to read its artifact or output; nine wait for order: prune-ccache, on every job that saves a cache it prunes, lint-tests-with-clang-tidy, on the three assert-coverage jobs passing, the lib/cpp definition scan, on lint-tests-with-clang-tidy, the integration test build, on the unit test run whatever its result, each tier's test run (unit, integration, supplemental e2e), on that tier's assert-...-are-...-tests job, and run-sv-tests-for-coverage and assert-supplemental-e2e-tests-are-e2e-tests, on the integration test run; a failed unit run stops no integration or e2e job"
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-20T00:00:00.000Z
---

# CI jobs wait only on what they read

In `.github/workflows/deltahdl.yml` a job lists another under `needs` only when it downloads that job's artifact or reads its output. A lint, dead-code or tier job never holds a build or a test back, save the tier jobs below. Nine jobs are exceptions. `prune-ccache` deletes superseded cache entries, so it waits for every job that saves one, and names each of them that no other job it names already waits on. `lint-tests-with-clang-tidy` waits for `assert-coverage-unit-tests`, `assert-coverage-integration-tests` and `assert-coverage-e2e-tests` by the user's choice of 2026-12-20, and its `if` starts it only once all three passed, so a red coverage gate skips it. The 17 shards of `assert-cpp-definition-is-used-in-lib-cpp-scan` wait for `lint-tests-with-clang-tidy`, by the user's choice of the same day, and run whatever its result: they and the `-report` job that merges their scans each carry the same `if`, because GitHub skips a job without one when any job further up its chain failed. By the user's choice of 2026-12-20 `build-integration-tests-for-coverage` waits for `run-unit-tests-for-coverage` and runs whether that job passed, failed or never ran: its `if` asks only that the run is not cancelled and that `link-libdeltahdl-for-coverage-testing`, whose library it builds on, passed. By the user's choices of the same day five more wait only for a pass: `run-unit-tests-for-coverage` waits for `assert-unit-tests-are-unit-tests`, `run-integration-tests-for-coverage` for `assert-integration-tests-are-integration-tests`, and `run-supplemental-e2e-tests-for-coverage` for `assert-supplemental-e2e-tests-are-e2e-tests`, so no tier's tests run until each is shown to belong to its tier; `run-sv-tests-for-coverage` and `assert-supplemental-e2e-tests-are-e2e-tests` wait for `run-integration-tests-for-coverage`, the latter through an `if` that names its result. The user wants the integration and e2e jobs to keep going after a unit failure, and GitHub skips a job with no `if` when any job further up its chain failed, so every integration and e2e job downstream of the unit run (`run-integration-tests-for-coverage`, `run-sv-tests-for-coverage`, `run-supplemental-e2e-tests-for-coverage` and the integration and e2e `assert-coverage-` jobs, besides the two tier checks and the build above) carries `!cancelled()` and a `needs.<job>.result == 'success'` for each job it names, never `!failure()`, which looks up the whole chain.

**Why:** On 2026-12-19 the user asked for every unnecessary `needs` to go, after jobs had been chained lint, dead-code scan, build, test on 2026-12-17 and 2026-12-18. Unchained jobs start at once, and a run shows its lint, dead-code and test failures together instead of one kind per push.

**How to apply:**

- Before adding a `needs`, find the `download-artifact` step or the `needs.<job>.outputs` expression that uses it; with neither, leave it out, unless the user asks for the order.
- When a job stops reading another's artifact, drop the `needs` and any `needs.<job>.result` in its `if`.
- A new job that saves a `ccache-build-`, `ctcache-`, `unit-results-` or definition cache joins `prune-ccache`'s list.
- A failed build still skips the tests that read it ([[a-skipped-test-job-shows-nothing]]).
