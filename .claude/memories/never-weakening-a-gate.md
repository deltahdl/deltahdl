---
name: never-weakening-a-gate
description: "A red gate is fixed in the code, never by weakening the gate; no threshold lowered, no check or job disabled, no name exempted, no continue-on-error."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 71fdefb1-3397-48b8-838f-7c5e17be7223
  modified: 2026-12-12T16:59:42.070Z
---

# Never weakening a gate

When a gate reports a breach, the code changes and the gate stays as it is.

**Why:** No person reviews the code that lands on `main`. The gates are the only thing between a defect and the tree, and a gate relaxed to let one change through stays relaxed for every change after it.

**How to apply:** Each of these weakens a gate and is never done to make a run green:

- lowering a threshold: the 100% line and branch coverage that `assert-coverage-unit-tests` in `.github/workflows/deltahdl.yml` holds the unit tests to over the library functions that reach nothing outside the process and `assert-coverage-integration-tests` holds the integration tests to over the rest, the 100% line and branch coverage that `assert-coverage-e2e-tests` holds the two end-to-end suites to over the program's own code in `src/main.cpp`, or the set of functions each of those jobs judges, the 100% line and branch coverage that `scripts/assert_python_coverage_of_each_tier/` holds each Python module's unit tests to over its functions that call nothing outside the process and its integration tests to over the rest, or the calls its `outside_calls.py` lists, the pass bar the sv-tests run holds deltahdl to, or a size, complexity or naming limit in `etc/clang_tidy/` (a raised limit, a removed prefix, a changed `Case`)
- disabling a clang-tidy check, or a job, such as `assert-no-inline-directives` or `assert-no-linter-config-files`
- adding a name to an `IgnoredRegexp` to get past a naming rule, where renaming the code is the fix
- adding `continue-on-error` to a step

A check is disabled, or a name exempted, only where a standard mandates exactly what the check forbids. The C++ standard's own names and the names IEEE 1800-2023 prints are examples, and the commit that does it names the clause. When a rule looks wrong, read the Google C++ Style Guide before touching the configuration.

Retiring a gate the user has deprecated is not weakening one. #12999 removed `assert-coverage`, which merged every suite's profile over the program and the library, on the user's decision ([[assert-coverage-was-removed]]); the three tier gates report every line and branch side it did, and judge more.
