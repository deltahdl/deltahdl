---
name: a-question-the-rules-answer-is-not-a-decision
description: "Before labelling an issue 'needs decision', and whenever one already labelled so is met, research the standard with `lrm.py related` (parent, sister, child, cousin, named and naming clauses, and those that hold all the question's terms), read each whole and weigh them together; act on an answer, and label only with a body that answers for every clause"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 51a015a3-4652-42ac-8c15-ce1bc6f6ae12
  modified: 2026-12-20T12:00:00.000Z
---

# A question the rules answer is not a decision

An issue is labelled 'needs decision' only for a question that the rules the hooks show ([rules-arrive-through-hooks](rules-arrive-through-hooks.md)), the issue itself, the linked issues and the standard all leave open. A question they answer is acted on, with its answer and what the answer rests on written into the issue.

**Why:** A question the rules already answer has its answer; labelled 'needs decision', it parks the issue on a person who can only restate that answer. Questions of order are the usual case, between issues the loop selects as much as anywhere: the rule to solve whatever issues the original one depends on answers them.

Issue #13280 showed what reading too little costs. It asked whether an associative array may take an unpack and said the standard leaves that open, after four clauses that all speak of streaming or bit-stream casts. The user doubted it and asked about the related clauses. §6.24.3, one of the four, already held half of the answer: it forbids a cast to an associative array. The parent clause held the other half, making an unpack the reverse of a pack, which is such a cast. No sentence names the case, but together they settle it. Two habits caused the miss: stopping at the clauses the question starts from, and calling a case open because no single sentence names it.

**The research comes first, both before the label goes on and when it is already there:**

1. Run `python3 .claude/scripts/lrm.py related <clause> ... --term <regex> --term <regex>`, with the clause of every construct the question touches and a term for each of the things whose meeting it asks about. For #13280 that is `related 11.4.14.3 7.8 --term associative --term stream`. It lists the clauses above and below each, those it names and those that name it, the sisters and cousins that hold a term, and every other clause that holds all the terms. The sisters that hold none are printed by title, to be weighed too.
2. Show every listed clause whole, and ask what it says about the question, alone and beside the others. What one clause says a construct is, and what another requires of any such thing, settle the case between them; that is a consequence, not an inference ([[lrm-source-of-truth]]).
3. When a clause brings in another construct or term, run `related` again with it added to the others. The hook goes by the last run.
4. When they settle the question, write the answer and its clauses into the issue, take the label off and work the issue.
5. When they leave it open, give the body a section `## What each related clause gives`, one item for each clause or group of clauses, saying what it gives the question or that it gives nothing and why, and then why together they leave it open. The older issues' "Clauses read" sections, which list a handful of clauses and say nothing of each, do not count. Put the label on in the same `gh issue create` or `edit` as that body, though the label be on already.

`.claude/hooks/decisions.py` holds this through `guard_bash.py`: the label is refused until each listed clause has been shown whole in the session and is answered for in that section. A question no clause bears on, such as loosening a hook, carries a line `No clause: <reason>` instead. The same hook says to do the research when a `gh issue view` or `list` shows the label without that section, `judge_run.py` prints `RESEARCH #N` for such an issue that a failure waits on, and autopilot counts an issue held up by one as work left. While a job other than the unit and integration coverage gates fails, an issue met that names none of its failures waits in `push_state.md` until that job passes ([[a-failed-job-is-fixed-first]]).

**How to apply:** Test the question against each of those rules and against the blocked-by links. For a question of what the language allows, read the rule in `~/IEEE 1800-2023.pdf`, and for a question about UVM read `~/IEEE 1800.2-2020.pdf` as well, writing what each read says into the issue, pages included. 1800.2-2020 defines the UVM class library rather than the language's rules, so reading it for a language question settles nothing (#5542 records this); the 2017 edition is no source of truth ([single-edition-1800-2023](single-edition-1800-2023.md)), and a library's code is not one either. Then read the clauses the research lists in these ways before calling anything open, each followed by a clause where it settled a question:

- **Beyond the clause.** The clause stating the parallel rule for a sibling construct, every clause that cites this one and every clause it names often settle what it leaves open (§16.3 and §17.3 make §16.14's list of places the whole grant).
- **A list is a summary.** When a rule lists constructs that have subclauses of their own, read each listed subclause before weighing readings of the list's wording (§34.5.10 to §34.5.14 and §34.5.20.2 fill in §34.5.27.2's list).
- **The premise.** When a question asks how two of deltahdl's own entities relate, check that the standard defines both. If one is only an artifact of the implementation, the question does not arise and the issue is a defect (§19.9 loads coverage per covergroup type, so a saved instance has no identity question to settle).
- **An open sentence covers only what it names.** Read every other sentence of the clause and the definition of each term it uses before calling anything beside an "implementation-specific" sentence open (§34.5.32.2 with §34.4's definition of an envelope).
- **Clause 37 in full.** Read every numbered detail to the end, examples included, and follow every arrow in Clause 37 that reaches the class, not only those in its own subclause; the vpiParent and prefix details often name the object (§37.17 detail 26 and §37.16 detail 31; §37.59's operand arrow to `pattern`).
- **The construct's own name.** Read what the construct's clause calls it and match that against each Clause 37 class's definition, not only against the cases the class lists (§16.8 with §37.15 details 1 and 3).
- **A drawn property with no stated value** does not clash with a shall that states the value for the same object (§37.42 against §37.60 detail 1).
- **A closed set without an exact match.** The construct takes the one defined value whose meaning holds for it, and a value outside the normative header is never an option; an integer property in a state no count can express takes vpiUndefined (§12.4.2 for unique0's vpiQualifier; §38.6 and Annex K for vpiDefDecayTime).
- **Rules over items nest.** A rule stated over items applies again to every nested item that fits its terms (§6.24.3's greedy rule inside a dynamic array of strings).
- **An unranked clash.** Read what each clause says it selects, which usually settles the order (§33.4.1.3 to §33.4.1.5 for a cell clause against an inherited liblist).
- **A shall outranks an example and a can** ([shall-outranks-examples-and-can](shall-outranks-examples-and-can.md)).
- **A concern the standard does not raise** does not make a shall optional: the shall is implemented, and the concern, if worth acting on, is a finding like any other ([[a-finding-goes-in-the-first-push-that-can-take-it]]).
- **A choice among conforming implementations** is not a decision for a person: strike every option that breaks a shall and pick from what is left, after reading the clause each constraint is credited to (§23.3.3.7, not §23.3.3.3, permits the inout-port merge).

Once the answer stands, write it into the issue and remove the label.
