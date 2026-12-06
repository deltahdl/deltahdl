---
name: lrm-source-of-truth
description: "~/IEEE 1800-2023.pdf (IEEE 1800-2023) decides what the code must do; every statement of what it requires rests on text read in the session, nothing is inferred, and a silence in the text is filed as a 'needs decision' issue, never filled; the standard beats the linter."
metadata:
  node_type: memory
  type: feedback
  originSessionId: b425c181-0dc9-4105-9628-ad8462acdd57
  modified: 2026-11-10T05:08:17.088Z
---

# The LRM is the source of truth

Check any change beyond pure cosmetics against `~/IEEE 1800-2023.pdf`, and do not let it conflict with what the clause says. `~/IEEE 1800-2023.pdf` is a symbolic link to IEEE 1800-2023, the SystemVerilog standard, and it decides what deltahdl implements.

**Why:** Mechanical lint fixes — enum base types, value initialisation, `auto`, boolean simplification — are behaviour-preserving and carry no risk. Deeper fixes do: resolving compile errors, collapsing a duplicate `CoverageControl` enum, renaming VPI or DPI functions. The standard mandates the VPI names (`vpi_printf`, `vpi_mcd_*`) and the §40.3 coverage-control constants, so satisfying a linter by renaming them breaks the conformance the project exists to achieve.

**How to apply:** Read the relevant clause before making a non-cosmetic change. When a linter and the standard disagree, say so rather than quietly breaking conformance.

Read the clause as well before stating what it allows, forbids or leaves open, whether in an answer, an analysis or an issue. A statement made from recollection can rest on another edition's text, or on what other tools accept, and then steers the advice built on it the wrong way.

Nothing about the standard is inferred. Every claim of what it requires, allows or forbids, in a commit, an issue, a test's expectation or an answer, rests on a sentence or syntax rule read in the session and cited by clause. deltahdl's own diagnostics, comments and code are never the source of a rule: they are what is being judged. When no sentence settles a point, as when a general rule would have to be stretched to a case it does not name, say the standard is silent there and file the point as an issue labelled 'needs decision', naming the clauses read, rather than reasoning out what it probably means or asking in the session.

**Why:** On 2026-12-06 a red-run fix went out resting on readings the text never states. It took §6.24.3's rules from deltahdl's error message, cited §27.4 for a sentence it does not contain, assumed that §10.8's default-correspondence rule governs an associative literal's `default:`, and treated a typed associative pattern as legal. That happened although this rule was already here, because recalling the rule was not the same as opening the clause.

**How to apply:** Before writing a claim about the standard, print the clause with `python3 .claude/scripts/lrm.py show <clause>` (`--doc 1800.2-2020` for UVM; `search <regex>` finds where a term appears) and find the sentence. If it is not there, write that the standard does not say, and stop there. Hooks enforce this, since a memory is not always recalled: the rule's text arrives with every prompt, commit, gh issue command, first edit and compaction, and a commit message, issue text, new `Subclause("…")` or answer that cites a clause not printed whole since the last compaction is refused, as is a sentence stating a requirement with no clause.
