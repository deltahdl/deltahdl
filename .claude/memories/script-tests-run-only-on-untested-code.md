---
name: script-tests-run-only-on-untested-code
description: "A Python script's or library module's tests run in deltahdl.yml only when no run has passed them on its current code; find-scripts-to-test decides, from a cache entry each passing leg of test-scripts saves."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 70d70959-46d0-4600-a39e-1a177cecb9d5
  modified: 2026-11-29T14:25:18.358Z
---

# Script tests run only on untested code

In `.github/workflows/deltahdl.yml`, the `test-scripts` job runs one leg, `test-<name>`, for each Python script or library module whose current code no run has passed the tests of. A push that leaves a script's code alone does not run that script's tests.

**Why:** The user asked that a push not run the tests of a script whose code it did not change. The check goes by the code, not by the push's diff, for two reasons. If a push cancels the run before it, the next push's diff would leave out the code the cancelled run never tested. And a script whose tests failed would look green on the next push that left it alone.

**How to apply:**

- `find-scripts-to-test` holds one row per script: the name, the tests pytest runs, the `--cov` module and the trees its code and tests read. It hashes the row and `git ls-files --stage` over those trees and the conftest and `__init__.py` files that tree of tests shares. It then asks `gh cache list` for `script-tests-passed-<name>-<hash>`, and puts the script in the matrix only when that entry is missing.
- A leg that passes saves that entry with `actions/cache/save`. A failed or cancelled leg saves nothing, so its script runs again next time.
- A new script or library module gets a row in the commit that adds its tests, listing every tree it imports from, such as `lib/python/run_tests_common/` for the two suite runners. A tree a script starts to import joins its row in the same commit, or a change there would not rerun its tests.
- A `workflow_dispatch` run tests every script.
- The Python scans stay ungated, as [scans-stand-on-their-own](scans-stand-on-their-own.md) has it.
