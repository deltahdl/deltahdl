---
name: lrm-source-of-truth
description: "~/IEEE 1800-2023.pdf (IEEE 1800-2023) decides what the code must do; every statement of what it requires rests on text read in the session, every statement of what deltahdl does carries the clause that judges it, nothing is inferred, and a silence in the text is filed as a 'needs decision' issue, never filled; the standard beats the linter."
metadata:
  node_type: memory
  type: feedback
  originSessionId: b425c181-0dc9-4105-9628-ad8462acdd57
  modified: 2026-12-11T06:23:29.960Z
---

# The LRM is the source of truth

Hold every change against `~/IEEE 1800-2023.pdf`, and let none conflict with what its clause says. `~/IEEE 1800-2023.pdf` is a symbolic link to IEEE 1800-2023, the SystemVerilog standard, and it decides what deltahdl implements. How a change under `src/`, `test/` or `lib/` declares the clauses it rests on, and the narrow route for a purely mechanical one, are set out in [[every-change-is-held-against-the-lrm]] and not repeated here.

**Why:** A fix made only to quiet a linter can still break conformance. Resolving compile errors, collapsing a duplicate `CoverageControl` enum and renaming VPI or DPI functions have all come up as lint work, yet the standard mandates the VPI names (`vpi_printf`, `vpi_mcd_*`) and the §40.3 coverage-control constants, so satisfying a linter by renaming them breaks the conformance the project exists to achieve. Whether a lint fix may skip its clauses is decided by the hook's token check, never by judging it harmless.

**How to apply:** Read the clauses a change rests on before making it, lint fixes included. When a linter and the standard disagree, say so rather than quietly breaking conformance.

Read the clause as well before stating what it allows, forbids or leaves open, whether in an answer, an analysis or an issue. A statement made from recollection can rest on another edition's text, or on what other tools accept, and then steers the advice built on it the wrong way.

Nothing about the standard is inferred. Every claim of what it requires, allows or forbids, in a commit, an issue, a test's expectation or an answer, rests on a sentence or syntax rule read in the session and cited by clause. deltahdl's own diagnostics, comments and code are never the source of a rule: they are what is being judged. When no sentence settles a point, as when a general rule would have to be stretched to a case it does not name, say the standard is silent there and file the point as an issue labelled 'needs decision', naming the clauses read, rather than reasoning out what it probably means or asking in the session.

**Why:** On 2026-12-06 a red-run fix went out resting on readings the text never states. It took §6.24.3's rules from deltahdl's error message, cited §27.4 for a sentence it does not contain, assumed that §10.8's default-correspondence rule governs an associative literal's `default:`, and treated a typed associative pattern as legal. That happened although this rule was already here, because recalling the rule was not the same as opening the clause.

Such a case is filed even when the user is in the session. Asked on 2026-12-11 (#5570) whether it should go to them in the conversation instead, the user kept filing: the wait for a person is what the label is for, the issue already carries the clauses read, and the number open is only a queue. Do not raise it again.

A finding is the gap between what deltahdl does and what a clause says, so state both, every time: in a summary, an issue title, a commit or a table row. "X is reported" or "X is checked as Y" says nothing until the cited sentence shows why that outcome is wrong, and a behaviour seen only by reading the code is called traced, not observed.

**Why:** On 2026-12-07 a summary listed new defects by behaviour alone, such as a class parameter's typed-pattern value being reported as not constant, without the clauses (§A.2.4, §A.8.3, §A.8.4, §10.9) that make that value a constant expression. The user had already asked once in the same session for every statement to be backed by the LRM.

The same holds for every statement of what deltahdl, a test or a CI run does, even in a status note written while waiting: the paragraph or item that says it also says what the clause requires there and whether deltahdl meets it. "A package-scoped array is taken as a single value" is a "so what?" until a clause, shown and cited, says what the element is due to hold.

**Why:** On 2026-12-07 the user asked a third time, after a status note described #5561's behaviour alone. The Stop hook then checked only sentences with normative words ("shall", "illegal", "the standard"), and a plain description of behaviour has none of them, so it passed.

The rule covers the reasoning as much as the output. Every step of the thinking that decides a fix, a test's expectation or a design's legality says what the standard requires there and cites a clause shown since the last compaction, or else marks the step as a fact about deltahdl's code (traced, with the clause that judges it) or about the repository's tooling (CI, coverage, clang-tidy: no clause). An expectation such as "this typedef should be that array type" is not reasoned from memory; the clause is opened first and named in the same thought.

**Why:** On 2026-12-08, while tracing a red run, the user saw a long stretch of thinking assert how designs should behave and why deltahdl behaved as it did, with none of it tied to the LRM, though the outputs it fed were checked by hooks.

A clause number set beside a claim, as in "§26.3: the name binds to base::row_t", links nothing. The link is a sentence that compares: deltahdl (or a test, or a design) does Y; the subclause requires X; so deltahdl breaks, or meets, that subclause. Both halves are spelled out, X in paraphrase of the sentence shown and Y as traced or run, and the verdict follows from comparing them.

**Why:** On 2026-12-08, minutes after the note above was saved, the user saw the next explanation still written as clause-labelled lines, "§6.18 and §6.22.1 (b): …", and said such a sentence means nothing; what counts is a sentence saying deltahdl does Y against a subclause that says to do X.

**How to apply:** Before writing a claim about the standard, print the clause with `python3 .claude/scripts/lrm.py show <clause>` (`--doc 1800.2-2020` for UVM; `search <regex>` finds where a term appears) and find the sentence. If it is not there, write that the standard does not say, and stop there. The rule's text arrives with every commit, push, gh issue command, first edit and compaction, since a memory is not always recalled, and a new `Subclause("…")` citing a clause not printed whole since the last compaction is refused. The text checks in `.claude/hooks/citations.py` run only on the message of a commit that changes `src/`, `lib/cpp/` or `test/src/`. In that message the hook refuses a clause not printed whole, a sentence stating a requirement with no clause, a block that says what deltahdl, a test or a run does without all three parts of the comparison (`behaviour_problems`), and a line that opens with a clause as its label. Answers and issue text still follow this rule, but no hook checks them.

**Why:** On 2026-12-10 the checks refused text about Claude's own hooks and scripts five times, in answers and issue bodies, and each refusal cleared by rewording alone (#9312). The user decided the checks belong only where deltahdl's code changes, and removed them from answers and issues. Widening them again is the user's call ([[rules-are-weighed-in-three-tiers]]).

Since 2026-12-08 `LRM_RULES` in `.claude/hooks/rules.py` states the comparison form and that it holds in the reasoning, so it arrives after every compaction whether or not this file is recalled.
