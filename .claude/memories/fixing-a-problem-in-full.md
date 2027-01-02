---
name: fixing-a-problem-in-full
description: "The cases an issue lists when its work starts are all it will hold: each gets a test and passes before the issue closes. The fix is written for the rule and not for the example, but a form found wrong or untested after the first change goes to an issue of its own, solved in the same push, unless the fix itself broke it."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 86699205-8167-4d43-95d1-668dd7cf1a13
  modified: 2026-12-28T15:00:00.000Z
---

# Fixing a problem in full

An issue is finished when every case it listed at the start of its work has a passing test. The list is settled then and does not grow, so that what the issue asks for stays plain.

- **Before the first change**, read the list against the clause. When its cases need more than one fix, split the issue so that each part has one ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)). Do not lengthen the list with other forms of the rule: file those that turn out wrong or untested.
- **The fix is written for the rule**, not shaped to the example the issue gives, so it may well correct forms the issue never lists.
- **After the first change** the list is closed. Another form of the rule found wrong or untested, in another place, with another type or written another way, is filed as an issue of its own, and the forms that one fix would correct together go into one issue. That issue is solved in the same push ([finish-what-is-started](finish-what-is-started.md)).
- **What the fix breaks, it mends.** A form that was right before the fix and is wrong after it belongs to the same issue, and so do the coverage gaps on the lines its commits add.

**Why:** Until 2026-12-28 the rule was to list every form in every place with every type, and to fix all that no other issue listed before closing. On that day #14409 grew from 6 cases to 16 and #14418 from 5 to 19 while they were worked, 9 of the first one's 10 new cases needed a second fix, and after four and a half hours neither was closed. The user chose issues small enough to close. On 2026-12-31 they chose that what is found along the way is solved in the same push after all, each problem under an issue of its own.

**How to apply:**

- For each forbidden form listed, write one test that it is reported, per [naming-the-report-in-a-rejection-test](naming-the-report-in-a-rejection-test.md), and one that the nearest allowed form is accepted without a report: a check written for a forbidden form tends to catch the legal one beside it.
- A case's test may already be in the tree with `DISABLED_` in front of its name, per [lrm-tests-issues-are-tests-only](lrm-tests-issues-are-tests-only.md). Trace through the code why it fails, then remove the prefix in the commit that makes it pass.
- Choose inputs that tell correct code from incorrect ([discriminating-test-inputs](discriminating-test-inputs.md)).
- Write each test before the fix, and trace that it fails on the old code because of the rule in hand and passes on the new; nothing is built here to show it ([verifying-through-ci](verifying-through-ci.md)). A test that fails for another reason has found another problem, which is filed. Never bend the tests around it.
- Before the push, trace the forms that worked before through the changed code, and find the tests that hold them, so that what the fix breaks is found by reading, before CI runs it.
- An issue about deltahdl itself, such as a coverage gap, has no rule behind it; fix the problem it names.
