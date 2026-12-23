---
name: fixing-a-problem-in-full
description: "Every case of an issue's rule (each allowed and forbidden form, in every place it can be written, with every operand or type it names, in each way its construct and type can be written) is listed before the fix; the fix reaches every case its issue lists and every case found that no passing test shows and no open issue lists, a test per case, before the issue closes, never only the example the issue gives."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 86699205-8167-4d43-95d1-668dd7cf1a13
  modified: 2026-12-23T00:00:54.000Z
---

# Fixing a problem in full

A fix reaches every case its issue lists, not only the example the issue gives, and an issue holds one problem under a rule ([one-indivisible-problem-per-issue](one-indivisible-problem-per-issue.md)). Before writing the fix, list every case of the rule:

- each form the rule allows and each form it forbids;
- each written in every place the standard lets that form appear: a module, interface, program, checker, package, class, generate block, task or function, or the compilation unit, as applies;
- each with every kind of operand or type the rule names;
- each way the construct and its type can be written, where their handling could differ: a type given by a keyword, through a typedef, written in place without a name, by a parameter or by a type reference, and a name reached directly, hierarchically, through a package or through a class handle.

Set aside each case a passing test already shows, and each one the open issue of another problem lists. Every other case is the work in hand, whether or not its issue lists it: write a test for each and make deltahdl pass all of them before the issue closes. How that work is divided into pushes is Claude's to judge ([work-is-pushed-after-each-verdict](work-is-pushed-after-each-verdict.md)).

**Why:** A fix shaped to one example leaves the rule's other forms as broken as they were. Each is met later by whichever session trips over it, so one fault in deltahdl surfaces as a chain of fixes, each paying for a CI run of its own. Listing the cases first and fixing them together ends the fault and saves those runs. A forbidden form needs its nearest allowed form tested beside it because a check written for the forbidden form tends to catch the legal form next to it too, and then reports an error on valid code.

**How to apply:**

- Draw the list from the clause itself, per [lrm-source-of-truth](lrm-source-of-truth.md); the cases the issue names are a start, not the whole.
- For each forbidden form, write one test that it is reported, per [naming-the-report-in-a-rejection-test](naming-the-report-in-a-rejection-test.md), and one that the nearest allowed form is accepted without a report.
- A case's test may already be in the tree with `DISABLED_` in front of its name, per [lrm-tests-issues-are-tests-only](lrm-tests-issues-are-tests-only.md). Trace through the code why it fails, then remove the prefix in the commit that makes it pass.
- A case found while fixing is fixed too. One the fix in hand corrects is added to the issue in hand; one that needs a fix of its own is another problem, filed as an issue when no open one lists it ([a-finding-goes-in-the-first-push-that-can-take-it](a-finding-goes-in-the-first-push-that-can-take-it.md)).
- Choose inputs that tell correct code from incorrect ([discriminating-test-inputs](discriminating-test-inputs.md)).
- Write each test before the fix and trace through the code why it fails because of the rule in hand; nothing is built here, so CI's run is the first to confirm it ([verifying-through-ci](verifying-through-ci.md)). A test that fails for another reason has found another problem, which is filed and fixed with tests of its own ([a-finding-goes-in-the-first-push-that-can-take-it](a-finding-goes-in-the-first-push-that-can-take-it.md)). Never bend the tests around it.
- Push the tests with the fix and let the CI run give the verdict over all of deltahdl ([verifying-through-ci](verifying-through-ci.md)).
- An issue about deltahdl itself, such as a coverage gap, has no rule behind it; fix the problem it names.
