---
name: lrm-tests-issues-are-tests-only
description: "An issue labelled lrm-tests is worked with tests alone, and a test that fails for a case an open issue lists goes under DISABLED_; a fault no open issue lists is filed and fixed in the same push, and every other issue lands each fix together with its tests."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 5dbdb501-d495-4164-9f4a-bd5e7f9f1fb3
  modified: 2026-12-23T00:00:54.000Z
---

# lrm-tests issues are tests only

An issue labelled `lrm-tests` asks for a test of every case of every rule in one section of a standard, and for nothing else. Its work changes nothing under `src/` for a case an open issue lists, however small the fix a failing test points to. It closes once every test it asks for is in the tree, and they go out in one push. A test deltahdl passes carries its plain name. A test deltahdl fails carries `DISABLED_` in front of its name, as in `TEST(Suite, DISABLED_Name)`: GoogleTest builds such a test but leaves it out of a run unless asked, so it neither passes nor fails. The commit that later makes it pass removes the prefix.

Every other issue is fair game for a fix: each src change goes out with the tests of the cases it corrects, in one commit or several, each passing under its plain name, and no src line lands uncovered ([fixing-a-problem-in-full](fixing-a-problem-in-full.md)). A test pushed ahead of its fix would fail the run, or sit disabled without showing anything.

**Why:** an `lrm-tests` issue exists so that every case has a test in `test/`, not only a sentence in an issue, with the prefixed tests marking exactly what is left. Keeping it to tests keeps that inventory separate from the fixes, which belong to the rule issues. A rule issue, by contrast, is finished only when the rule works, so its tests and its fix travel together.

**How to apply:**

- For an `lrm-tests` issue, trace each new test through the code under its plain name ([verifying-through-ci](verifying-through-ci.md)), and judge whether deltahdl passes it. A test that passes keeps its plain name. A test that fails because deltahdl does not do what its case states takes the prefix when an open issue lists the case. A test failing for another reason is wrong and is corrected, or has found a defect of another rule, which is filed and fixed with a test of its own ([finish-what-is-started](finish-what-is-started.md)).
- Whatever the new tests find that no open issue lists, a case deltahdl fails or a defect of another rule, is filed as an issue and fixed in the same push, in commits that name that issue, by the user's choice of 2026-12-31 ([finish-what-is-started](finish-what-is-started.md)). So its test carries its plain name. Only a case that an older open issue lists takes the prefix.
- The `lrm-tests` push also finishes each rule issue all of whose cases now pass under their plain names, closed once its runs are clean ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)): that records conformance found, not a fix.
- Choose a name no other test has once the prefix is gone.
- A test carrying the prefix shows nothing about its case. The case stays unticked in its rule's open issue, where there is one, with the test named beside it ([a-rule-conforms-only-when-tests-show-it](a-rule-conforms-only-when-tests-show-it.md)).
- A test CI shows failing under its plain name takes the prefix in a push of its own.
- On CI, a test carrying the prefix runs when `--gtest_also_run_disabled_tests --gtest_filter=Suite.DISABLED_Name` is passed to its binary.
- The fix of a rule removes the prefix from every test of the rule, and closes its issue only when none of its cases' tests still carries one.
- A test that cannot compile because it needs a declaration deltahdl lacks waits for its fix, its case naming the declaration.
