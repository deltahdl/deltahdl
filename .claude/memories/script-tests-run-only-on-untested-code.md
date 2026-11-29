---
name: script-tests-run-only-on-untested-code
description: "Each Python script or library module has a standing test-<name> job in deltahdl.yml, skipped when determine-which-script-tests-to-run finds a recorded pass on its current code, and needed by every job that runs the script and every test job whose tests read it."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 70d70959-46d0-4600-a39e-1a177cecb9d5
  modified: 2026-11-29T17:24:09.863Z
---

# Script tests run only on untested code

In `.github/workflows/deltahdl.yml`, each Python script under `scripts/` and each library module under `lib/python/` has a standing job of its own, `test-<name>`, such as `test-run-sv-tests` or `test-lib-run-tests-common`. Each one runs `.github/actions/test-python-package`: pytest over its tests under a 100% line and branch coverage gate, then a record of the pass saved to the Actions cache. A job is skipped when a run has already passed its tests on its current code.

The test jobs gate the work that relies on them. A job that runs a script needs that script's test job, as `sv-tests-coverage` needs `test-run-sv-tests`; `run-sv-tests-<variant>` reaches it through `unit-test-<variant>`. A test job needs the test jobs of the libraries its tests read, as `test-run-sv-tests` needs `test-lib-run-tests-common` and `test-lib-test-utils`.

**Why:** The user asked for one standing job per script rather than one matrix job. They also asked that a push not run the tests of code it left alone, and that a script whose tests have not passed never be run by a later job. The check goes by the code, not by the push's diff, for two reasons. A cancelled run's changes would otherwise never be tested. And a script whose tests failed would look green on the next push that left it alone.

**How to apply:**

- `determine-which-script-tests-to-run` holds one row per test job: the name, the tree of the code it tests, then every other tree its code and tests read. It hashes the job's own text in the workflow and `git ls-files --stage` over those trees, the conftest and `__init__.py` files that tree of tests shares, and the action. It then asks `gh cache list` for `script-tests-passed-<name>-<hash>`. For each name it outputs `<name>` as `passed` or `untested`, and `<name>-key` for the job to record under.
- A row reading the code of a library whose own tests this run tests is `untested` too. Library rows come first in the table so that rows after them can read their verdict.
- A test job's condition is `!cancelled() && !failure()` and its output being `untested`. A failed or cancelled job records nothing, so it runs again next time.
- A job that runs a script and carries `!cancelled() && !failure()` needs only the test job, since a failure above it stops it. The test job may be above it through another job it lists, and then it is not listed itself, as [a-need-another-need-implies-is-left-out](a-need-another-need-implies-is-left-out.md) has it. A job whose own condition lets some failures above it through also needs `determine-which-script-tests-to-run`, and adds `(needs.test-<name>.result == 'success' || needs.determine-which-script-tests-to-run.outputs.<name> == 'passed')`. A skip alone could mean either a recorded pass or a failure above the test job. That clause is left out when another clause already requires it, as `needs.unit-test-<variant>.result == 'success'` does in `run-sv-tests-<variant>`, by the reasoning in [a-need-another-need-implies-is-left-out](a-need-another-need-implies-is-left-out.md).
- A new script or library module gets its job, its row and its two outputs in the commit that adds its tests. Every tree it reads goes in its row, and the test jobs of those libraries go in its job's `needs`. A tree it starts to read joins both in the same commit.
- A `workflow_dispatch` run tests every script.
- The Python scans stay ungated, as [scans-stand-on-their-own](scans-stand-on-their-own.md) has it.
- Every job below a test job needs a status function in its condition, as [a-skipped-job-skips-every-default-job-below-it](a-skipped-job-skips-every-default-job-below-it.md) explains.
