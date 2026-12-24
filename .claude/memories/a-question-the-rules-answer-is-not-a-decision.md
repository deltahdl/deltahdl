---
name: a-question-the-rules-answer-is-not-a-decision
description: "Ways of reading IEEE 1800-2023 that settled questions which looked open, to go through before an issue is labelled 'needs decision'; the hook that guards the label asks for the research but can't tell whether the clauses were read well."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 51a015a3-4652-42ac-8c15-ce1bc6f6ae12
  modified: 2026-12-24T03:20:53.000Z
---

# A question the rules answer is not a decision

`.claude/hooks/decisions.py` refuses the label 'needs decision' until the clauses around a question have been shown and answered for, and says how that is done. This note holds what it can't check: the ways of reading that settled a question which had looked open.

**Why:** A question the standard already answers, left for a person, parks its issue on someone who can only restate the answer. Issue #13280 asked whether an associative array may take an unpack and called the standard silent, though §6.24.3 and the parent clause of the streaming operators answer it together. Two habits caused that: stopping at the clauses the question starts from, and calling a case open because no single sentence names it.

**How to apply:** Read `~/IEEE 1800-2023.pdf` for a question about the language. 1800.2-2020 defines the UVM class library and settles nothing about the language (#5542). Then try each of these, every one followed by a clause where it settled a question:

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
