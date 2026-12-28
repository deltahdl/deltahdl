---
name: one-indivisible-problem-per-issue
description: "An issue holds one problem, small enough to finish in one push: one thing deltahdl gets wrong or leaves untested that one fix corrects, with the cases known to need it. A problem is not a rule, and one rule can hold several. An open issue found holding two is split, whether or not a decision is needed, and issues holding one problem are merged. One task and one push hold one issue."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 86699205-8167-4d43-95d1-668dd7cf1a13
  modified: 2026-12-28T15:00:00.000Z
---

# One indivisible problem per issue

An issue holds one problem: one thing deltahdl gets wrong, or leaves untested, that one fix corrects. A problem is not a rule. A rule is what a standard requires, and one rule can hold several problems, such as a forbidden form that the parser lets through inside a class and the elaborator lets through inside a package.

- **An issue of a standard** holds one problem under a rule the standard states. It lists the cases known to need its fix, with each forbidden form beside its nearest allowed form, and names the open issues of the rule's other problems. Once its work has started the list is closed ([fixing-a-problem-in-full](fixing-a-problem-in-full.md)).
- **An issue about deltahdl itself**, such as a coverage gap or a harness defect, holds one defect with one fix.

Two cases that one fix corrects are one problem, even when they were found apart. A new issue is filed for every finding no open issue lists, and holds that one problem, or that one question when it needs a person's decision ([finish-what-is-started](finish-what-is-started.md)). Issues already open are put right this way:

- An open issue found holding two problems is split before its work starts, or as soon as the second one shows: it keeps the first, and a new issue takes the other, labelled `needs decision` when only a person can settle it. The body of each names the other.
- Open issues found holding one problem are merged into the lowest-numbered of them, and the others are closed as duplicates of it.
- The tracker that counts them (#3640 and its like) is adjusted to match.

**Why:** An issue holding a problem that can be fixed beside a question that cannot be answered never closes: it sits open with one half done, and nothing in the tracker says which half is left. An issue holding two problems takes two rounds of fix, tests and CI before it closes, and one whose list grows while it is worked may take any number. Measuring an issue by the rule mixes the two, since a rule can hold several problems.

**How to apply:** Before starting an issue's work, ask what deltahdl gets wrong and which fix corrects it. When its cases show a second problem, split it off. Two symptoms of one defect are one problem: what divides problems is the fix, not the file list.

**One issue, one task, one push.** By the user's choice of 2026-12-28 a task holds one issue even where another's fix would change the same files, and its push carries that issue alone. `.claude/hooks/guard_task.py` and `whole_task.py` hold to it. A batch of coverage gaps is the exception, since its aim is a number of gaps ([[coverage-gaps-are-closed-in-batches]]). An issue that turns out to need another solved first gives way to it ([[finish-what-is-started]]).
