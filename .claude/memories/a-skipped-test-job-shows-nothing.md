---
name: a-skipped-test-job-shows-nothing
description: "A run that failed lint skipped its unit-test jobs, so a judge verdict that names no failed test says nothing about the tests; check the test jobs ran before claiming a case passed."
metadata:
  node_type: memory
  type: project
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-12T16:58:15.479Z
---

# A skipped test job shows nothing

In deltahdl.yml the unit-test, coverage and sanitizer jobs wait on the lint jobs. When a lint job fails, every one of them is skipped. `judge_run.py --whole` then lists only the lint failure. The fact that it names no failed test does not mean any test passed.

**Why:** A verdict that names no failed test reads like a pass, but when the test jobs were skipped no case was checked, and a claim of conformance written from it into a pushed message has to be corrected afterwards.

**How to apply:** Before saying a test passed, or that a case conforms ([[a-rule-conforms-only-when-tests-show-it]]), check that the run's unit-test jobs ran rather than being skipped. Take the verdict on a red-on-lint push's cases from the run of its fix push ([[verifying-through-ci]]).

The same hole reaches `judge_run.py` through the failures it excuses: the three tier coverage gates sit in the `needs` of all five platform builds, so when one fails every platform and sanitizer test shard is skipped ([[platform-builds-wait-on-the-coverage-gates]]). A run whose only failures are those three gates and `assert-cpp-definition-is-used-report` is a success, so the judge says CLEAN when the test jobs are skipped behind those four alone; a test job that failed, or one skipped behind any other excused failure, gives TESTS DID NOT PASS, and no issue closes on such a run. No rule gates anything on the platform builds, so a platform job skipped behind those four holds no issue open: an issue whose cases sit in it closes on such a run, and is reopened if a later run of that job shows a case failing.
