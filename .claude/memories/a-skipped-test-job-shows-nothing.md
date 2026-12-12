---
name: a-skipped-test-job-shows-nothing
description: "A run that failed lint skipped its unit-test jobs, so a judge verdict that names no failed test says nothing about the tests; check the test jobs ran before claiming a case passed."
metadata:
  node_type: memory
  type: project
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-12T02:59:09.193Z
---

# A skipped test job shows nothing

In deltahdl.yml the unit-test, coverage and sanitizer jobs wait on the lint jobs. When a lint job fails, every one of them is skipped. `judge_run.py --whole` then lists only the lint failure. The fact that it names no failed test does not mean any test passed.

**Why:** On 2026-12-07, run 47893343271 of 711093477 (#7816) failed clang-tidy shard 13. I said deltahdl met #7816's cases because the verdict named no failed test, and wrote that into 9a28c111b's pushed message. In fact every unit-test job had been skipped. The claim had to be corrected afterwards.

**How to apply:** Before saying a test passed, or that a case conforms ([[a-rule-conforms-only-when-tests-show-it]]), check that the run's unit-test jobs ran rather than being skipped. Take the verdict on a red-on-lint push's cases from the run of its fix push ([[verifying-through-ci]]).

The same hole reached `judge_run.py` through the failures it excuses: the coverage gates sit in the `needs` of all five platform builds, so when one fails every platform and sanitizer test shard is skipped. On 2026-12-09, when the gate there was the deprecated `assert-coverage` job, the judge excused its failure as a coverage gate and still said CLEAN (run 48267101108 of 407f11913). Since #5515 the judge says TESTS DID NOT PASS whenever a test job was skipped or failed behind an excused failure, and no issue closes on such a run. Since #12999 removed `assert-coverage`, the builds wait on the three tier gates instead ([[platform-builds-wait-on-the-coverage-gates]]). On 2026-12-11 the user set that a run whose only failures are those three gates and `assert-cpp-definition-is-used-report` is a success, so the judge now says CLEAN when the test jobs are skipped behind those four alone; a test job that failed, or one skipped behind any other excused failure, still gives TESTS DID NOT PASS. The user also said that day that no rule gates anything on the platform builds, so a platform job skipped behind those four holds no issue open: an issue whose cases sit in it closes on such a run, and is reopened if a later run of that job shows a case failing ([[platform-builds-wait-on-the-coverage-gates]]).
