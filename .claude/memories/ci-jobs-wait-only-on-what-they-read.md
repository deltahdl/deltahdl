---
name: ci-jobs-wait-only-on-what-they-read
description: "In deltahdl.yml no job but prune-ccache and prune-pip-caches runs once a job it waits on failed, so no other job carries a condition that lets it; a job names another in `needs` only to read its artifact or output, save nine that wait for order: prune-ccache and prune-pip-caches, each on every job that saves a cache it prunes; the coverage compile of libdeltahdl, on the two lint jobs and on the src and the lib/cpp definition report; the integration test build, on the unit test run; each tier's test run (unit, integration, supplemental e2e) and run-sv-tests, on that tier's assert-...-are-...-tests job; and the supplemental e2e tier check, on the integration test run"
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-23T00:00:00.000Z
---

# CI jobs wait only on what they read

In `.github/workflows/deltahdl.yml` a job lists another under `needs` only when it downloads that job's artifact or reads its output. Nine jobs wait for order besides, each by the user's choice:

- `prune-ccache` deletes superseded cache entries, so it waits for every job that saves one, and names each of them that no other job it names already waits on. It runs once they are done, whether they passed, failed, were skipped or were cancelled with the run.
- `prune-pip-caches` does the same for the `pip-` entries, on every job of this workflow that saves one; those of the other four workflows it cannot wait on.
- `compile-libdeltahdl-for-coverage-testing` waits for `lint-src-with-clang-tidy`, `lint-tests-with-clang-tidy`, `assert-cpp-definition-is-used-in-src-report` and `assert-cpp-definition-is-used-in-lib-cpp-report`, so nothing is compiled for coverage, and no test built or run on it, until every shard of both lint jobs and both definition checks have passed. The two lint jobs and the two definition scans wait on nothing.
- `build-integration-tests-for-coverage` waits for `run-unit-tests-for-coverage`.
- `run-unit-tests-for-coverage`, `run-integration-tests-for-coverage` and `run-supplemental-e2e-tests-for-coverage` each wait for their tier's `assert-…-are-…-tests` job, and `run-sv-tests-for-coverage` for the e2e one.
- `assert-supplemental-e2e-tests-are-e2e-tests` waits for `run-integration-tests-for-coverage`.

No job but these two runs once a job it waits on has failed, been skipped or been cancelled. GitHub does this for a job with no `if`, and for one whose `if` calls none of `always()`, `cancelled()`, `failure()` and `success()`, so no other job of this workflow overrides it. `prune-ccache` carries `always()`, since the jobs before it save their caches whether or not they pass, and those that a cancel stops midway save theirs as well. `needs.<job>.result` is `cancelled` both for a job stopped midway and for one that never started, so no condition can ask whether one of them ran; none is needed, since the script deletes only an entry that a newer one has replaced. A push that cancels a run waits for its prune, 8 to 32 seconds in the runs of 2026-12-23.

`prune-pip-caches` carries `always()` too. It deletes a `pip-` entry only when a newer one of the same job exists and its hash is that of no workflow file as it stands, which no job can still restore. It deletes at most 100 a run, oldest first, and prints how many there were.

The jobs that run only when a script changed carry `!cancelled() && !failure()` beside that test, which stops them too.

**Why:** On 2026-12-19 the user had every unnecessary `needs` removed, so that a run shows its failures together. On 2026-12-23 they put the lint and definition jobs in a chain and asked that no job run after one it depends on failed. That replaced every earlier exception, the one of the same morning included, by which the unit tests ran after a failed tier check, and those by which the integration and e2e jobs went on after a failed unit run. Later that day they put the coverage compile at the end of that chain, and, finding the caches unpruned after a failed lint, said that `prune-ccache` is to run whatever the jobs before it did, and then in a cancelled run too. The same day they took the chain apart again, all but the coverage compile's wait, and asked for a job that prunes the pip caches and always runs, last rather than first, so that it also clears what its own run replaced. Then they had the coverage compile wait on both definition reports, and that evening on both lint jobs as well.

**How to apply:**

- Before adding a `needs`, find the `download-artifact` step or the `needs.<job>.outputs` expression that uses it; with neither, leave it out, unless the user asks for the order.
- Give no job but the two that prune an `if` that lets it start after a failed, skipped or cancelled dependency. A step may still carry `always()` to save a cache.
- A new job that saves a `ccache-build-`, `ctcache-`, `unit-results-` or definition cache joins `prune-ccache`'s list, unless a job on it already waits on the new one. One that saves a `pip-` cache joins that of `prune-pip-caches` in the same way, and a workflow file that gains a pip cache joins `HASHES_IN_USE` of `prune-pip-caches`.
- A failure hides what the jobs behind it would have shown, so a run that lists one failure is not the whole list ([[a-skipped-test-job-shows-nothing]]).
