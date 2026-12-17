---
name: one-indivisible-problem-per-issue
description: "An issue holds one problem: one thing deltahdl gets wrong or leaves untested that one fix corrects, listing every case that fix corrects. A problem is not a rule, and one rule can hold several. An open issue found holding two has both fixed before it closes, only a problem that needs a decision being split off into an issue of its own, and issues holding one problem are merged."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 86699205-8167-4d43-95d1-668dd7cf1a13
  modified: 2026-12-17T04:30:00.000Z
---

# One indivisible problem per issue

An issue holds one problem: one thing deltahdl gets wrong, or leaves untested, that one fix corrects. A problem is not a rule. A rule is what a standard requires, and one rule can hold several problems, such as a forbidden form that the parser lets through inside a class and the elaborator lets through inside a package.

- **An issue of a standard** holds one problem under a rule the standard states. It lists every case of the rule that its fix corrects, each form in each place it can be written ([fixing-a-problem-in-full](fixing-a-problem-in-full.md)), with each forbidden form beside its nearest allowed form, and names the open issues of the rule's other problems.
- **An issue about deltahdl itself**, such as a coverage gap or a harness defect, holds one defect with one fix.

Two cases that one fix corrects are one problem, even when they were found apart. A new issue is filed only for a finding made after a push has gone out, and holds that one problem, or for one that needs a person's decision, and holds that one question ([a-finding-goes-in-the-first-push-that-can-take-it](a-finding-goes-in-the-first-push-that-can-take-it.md)). Issues already open are put right this way:

- An open issue found holding two problems is not split, since both can be fixed without another issue. They are fixed in the push that works it, in commits of their own, and it closes once both are solved. When one of them needs a decision, that one alone moves to an issue of its own labelled `needs decision`, so that the rest can be fixed and closed.
- Open issues found holding one problem are merged into the lowest-numbered of them, and the others are closed as duplicates of it.
- The tracker that counts them (#3640 and its like) is adjusted to match.

**Why:** An issue holding a problem that can be fixed beside a question that cannot be answered never closes: it sits open with one half done, and nothing in the tracker says which half is left. An issue holding one case of a problem closes too soon: its fix reaches that case, and the other cases the same fix should reach surface later, one after another. Measuring an issue by the rule mixes the two, since a rule can hold several problems.

**How to apply:** Before starting an issue's work, ask what deltahdl gets wrong and which fix corrects it, and list every case that fix should reach. When the list shows a second problem, plan both fixes for the same push. Two symptoms of one defect are one problem: what divides problems is the fix, not the file list.
