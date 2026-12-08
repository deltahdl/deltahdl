---
name: a-skipped-test-job-shows-nothing
description: "A run that failed lint skipped its unit-test jobs, so a judge verdict that names no failed test says nothing about the tests; check the test jobs ran before claiming a case passed."
metadata:
  node_type: memory
  type: project
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-07T19:05:39.084Z
---

# A skipped test job shows nothing

In deltahdl.yml the unit-test, coverage and sanitizer jobs wait on the lint jobs. When a lint job fails, every one of them is skipped. `judge_run.py --whole` then lists only the lint failure. The fact that it names no failed test does not mean any test passed.

**Why:** On 2026-12-07, run 47893343271 of 711093477 (#7816) failed clang-tidy shard 13. I said deltahdl met #7816's cases because the verdict named no failed test, and wrote that into 9a28c111b's pushed message. In fact every unit-test job had been skipped. The claim had to be corrected afterwards.

**How to apply:** Before saying a test passed, or that a case conforms ([[a-rule-conforms-only-when-tests-show-it]]), check that the run's unit-test jobs ran rather than being skipped. Take the verdict on a red-on-lint push's cases from the run of its fix push ([[verifying-through-ci]]).
