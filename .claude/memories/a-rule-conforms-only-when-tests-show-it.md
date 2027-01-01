---
name: a-rule-conforms-only-when-tests-show-it
description: "When a clause is checked against deltahdl, a case of a rule conforms only when a test in the tree exercises that case and asserts the standard's outcome; reading src/ never settles it, and an untested case is a finding, filed as an issue whose test and fix go into the same push; the tests and the open issues are the only record of conformance."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 86699205-8167-4d43-95d1-668dd7cf1a13
  modified: 2026-12-19T17:30:00.000Z
---

# A rule conforms only when tests show it

When a clause of a standard is checked against deltahdl, whether in a reconciliation, a recheck or a survey of one subclause, every case of every rule in it is looked up in `test/`. A case conforms only when a test exercises that exact case and asserts the outcome the standard gives. CI runs every test on every push, so a test on a green `main` is a run showing the case holds. A case with no such test is a finding, whatever reading `src/` suggests about it: it is filed at once, and its test, with the fix it needs when the test fails, goes into the push of the work it was found in, per [finish-what-is-started](finish-what-is-started.md). A test whose name begins with `DISABLED_` is left out of every run and shows nothing, so its case is not met: the fix belongs to the open issue that lists it, and where none does the case is a finding like any other ([lrm-tests-issues-are-tests-only](lrm-tests-issues-are-tests-only.md)).

**Why:** Reading code predicts how it behaves, and the prediction fails often enough that a verdict reached by reading cannot be trusted to have found every fault: a path that looks right fails on an input nobody traced, and a fault behind an earlier failure stays out of sight. A test is evidence that CI checks again on every push. A list of untested cases also says exactly what is left, where a verdict from reading says nothing about what was skipped.

The tests are the record of what deltahdl meets, and the open issues are the record of what it does not yet meet. No third record of conformance, such as a file mapping rules to tests, is kept beside them.

**Why:** Tests written first under test-driven development already name every case deltahdl handles, and CI checks them on every push; a parallel record would repeat them and drift from them. What tests cannot show is a rule nobody has written a test for, and that is found by reading the standard, a section at a time through its Reconcile issue (see the autopilot skill), and answered with the test itself.

**How to apply:** List each rule's cases: each form it allows and each it forbids, in every place the standard lets that form appear, with every kind of operand or type it names, and in each way the construct and its type can be written. This is for checking a clause; the list of an issue being fixed does not grow ([fixing-a-problem-in-full](fixing-a-problem-in-full.md)). For each case, search all of `test/` (unit, integration and end-to-end) for a test of it in three ways: by the subclause in the file name, by the `Subclause("…")` a report test names, and by the construct's own source text, since the test may sit under a neighbouring clause ([searching-for-an-existing-report-before-adding-one](searching-for-an-existing-report-before-adding-one.md)). Note the test that covers each case, and write one for each case that has none. Only a test asserting the outcome, run by CI, shows the case conforms ([verifying-through-ci](verifying-through-ci.md)).
