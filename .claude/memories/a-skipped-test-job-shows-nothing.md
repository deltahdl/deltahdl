---
name: a-skipped-test-job-shows-nothing
description: "A test job is skipped when a build it reads from fails, so a judge verdict that names no failed test says nothing about the tests; check the test jobs ran before claiming a case passed."
metadata:
  node_type: memory
  type: project
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-14T02:13:32.595Z
---

# A skipped test job shows nothing

In deltahdl.yml a job waits only on the jobs whose artifacts or outputs it reads, so a failed lint job holds no test job back. A failed build does: when the coverage library, a unit or integration test build, or a platform build fails, every test job that reads what it builds is skipped. `judge_run.py --whole` then lists only the build failure. The fact that it names no failed test does not mean any test passed.

**Why:** A verdict that names no failed test reads like a pass, but when the test jobs were skipped no case was checked, and a claim of conformance written from it into a pushed message has to be corrected afterwards.

**How to apply:** Before saying a test passed, or that a case conforms ([[a-rule-conforms-only-when-tests-show-it]]), check that the run's unit-test jobs ran rather than being skipped. Take the verdict on the cases of a push whose build failed from the run of its fix push ([[verifying-through-ci]]).

The same hole reached `judge_run.py` through the failures it excuses while the three tier coverage gates sat in the `needs` of all five platform builds; since 2026-12-13 those builds and their test jobs are parked in `deltahdl.yml.bak` and do not run at all ([[platform-builds-wait-on-the-coverage-gates]]). A run whose only failures are those three gates and `assert-cpp-definition-is-used-in-src` is a success, but since 2026-12-18 the library build, and every build and test after it, waits on `assert-cpp-definition-is-used-in-src`, so a test job skipped behind it checked nothing. The judge says CLEAN when the test jobs are skipped behind the three tier gates alone; a test job that failed, or one skipped behind any excused failure, `assert-cpp-definition-is-used-in-src` included, gives TESTS DID NOT PASS, and no issue closes on such a run. No rule gates anything on the platform builds, so a platform job skipped behind those three gates holds no issue open: an issue whose cases sit in it closes on such a run, and is reopened if a later run of that job shows a case failing.
