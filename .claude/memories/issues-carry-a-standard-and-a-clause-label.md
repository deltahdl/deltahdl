---
name: issues-carry-a-standard-and-a-clause-label
description: "An issue about a rule of a standard is labelled with that standard (IEEE 1800-2023, IEEE 1800.2-2020 or IEEE 1735-2023) and with its clause in that standard (§N or Annex X); the clause labels belong to no one standard, so neither label is enough alone"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 0ce081b6-fd14-4da5-87da-08ca53aae436
  modified: 2026-12-17T04:30:00.000Z
---

# Issues carry a standard label and a clause label

Every issue that concerns a rule of a standard carries two labels: the label
of the standard it falls under, `IEEE 1800-2023`,
`IEEE 1800.2-2020` or `IEEE 1735-2023`, and the label of its clause in that
standard, `§N` or `Annex X`. All three standards are divided into numbered
clauses and lettered annexes, so the same rule holds for each. An issue about
deltahdl itself rather than a standard's rule, such as a coverage gate's gap
in one file or a defect in the test harness, falls under no standard and
carries neither.

A defect in deltahdl's own code still concerns a rule when the tests of that
rule rest on it. Such a defect is state that only tests read, kept beside the
code that really applies the rule. Its fix has to rewrite those tests to
assert what deltahdl produces, so the issue lists the rule's cases and carries
the rule's two labels.

An issue about `.claude/memories/` carries the `memories` label, and no other
issue does. One about `.claude/hooks/` or `.claude/scripts/` carries the
`hooks` label. Either carries `needs decision` as well when its fix would
loosen a gate or a hook or reverse a decision of the user's
([[rules-are-weighed-in-three-tiers]]). This lets autopilot work either label
while skipping `needs decision`.

**Why:** the `§N` and `Annex X` labels are shared by the three standards, and
each label's description says only that it is that clause of the standard the
standard label names. The pair is what identifies a clause: `§5` alone could
be Clause 5 of any of them, and the standard label alone cannot place an issue
within its standard.

**How to apply:** an issue is filed for deltahdl only when a finding is made
after a push has gone out or needs a person's decision
([[a-finding-goes-in-the-first-push-that-can-take-it]]). Pass `gh issue create`
both `--label` flags above, or `memories` or `hooks`, and add
`--label "needs decision"` only for the second kind. When the clause has no label yet, such as a clause number past the highest one
IEEE 1800-2023 has, create it first with `gh label create` and the same form
of description. When bringing an issue up to date, add whichever of the two is
missing.
