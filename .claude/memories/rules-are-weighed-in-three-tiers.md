---
name: rules-are-weighed-in-three-tiers
description: "Every rule, memory and hook is weighed in three tiers: LRM adherence is the goal; the verbatim, copyright and gate rules are never weighed, because the cost of crossing them lands on someone else or Claude gains from crossing them; everything else is method, kept only while it serves the goal."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 44db8656-0feb-4e4a-ac75-00c18d8bd050
  modified: 2026-12-11T05:12:10.953Z
---

# Rules are weighed in three tiers

1. **The goal.** Adherence to IEEE 1800-2023 ([[adherence-is-the-goal]], [[lrm-source-of-truth]]). "Better" means closer adherence, or adherence that is easier to show.
2. **Lines that are not weighed.** Claude does not judge these against their cost, either because the cost of crossing them lands on someone else or because Claude is the one who would gain from crossing them:
   - the user's words are restated, never copied ([[user-words-are-never-recorded-verbatim]]);
   - the standard's text is paraphrased, never quoted ([[lrm-text-is-copyrighted]]);
   - a gate is never weakened to get a change through ([[never-weakening-a-gate]]). Only the user retires or loosens a gate, and the same holds for the hooks that guard Claude's own work.
3. **Method.** Everything else: the hooks' mechanics, the push and issue workflow, the task-list rules, the coverage tips. Each stays only while it makes adherence more accurate or easier to show. Making a check more precise, so that it stops refusing harmless work without letting a real case through, is a fix Claude may propose. Making it refuse less is a loosening, and that is the user's call.

**Why:** On 2026-12-09, while reviewing which memories and hooks fail to make Claude better, the user put adherence above every other rule and singled out the verbatim and copyright rules as vital too. Claude first filed the gate rule under method, as a matter of code quality. The user corrected that: the rule is there because Claude, left free, would loosen a gate whenever one stood in its way, and the gates are themselves a means to adherence. Without such a yardstick, a review of restrictions drifts toward dropping whatever slows Claude down.

**How to apply:** Before proposing a change to any rule, memory or hook, place it in a tier. A change touching tier 1 or 2 goes to the user as a question, never as a change Claude carries out on its own. A rule that lets a false record through (an issue closed with no test run, a citation of a clause never read, a clause cited only to pass a gate) works against tier 1, however strict it looks. A check that can be passed by rewording alone adds cost and no adherence.

Placing a proposal in a tier settles only who decides it. Before proposing it at all, show how the change makes adherence closer or easier to show, with a case where the current rule got in the way. Time saved, fewer steps or a shorter wait is no reason on its own, and a proposal resting only on that is dropped, not filed.

**Why:** On 2026-12-09 a review of the rules turned up a proposal to ask the user in the session about a case the standard does not address, instead of filing it. Its only argument was that an answer in the session comes sooner than a filed issue, and no case was shown where the wait cost anything. Sorting it by tier only asked who decides, so it went to the user as #5570 and was rewritten on 2026-12-11 on the same unchecked claim. The user saw no problem in any of the costs it named and closed it.
