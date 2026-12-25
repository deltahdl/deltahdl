---
name: lrm-source-of-truth
description: "~/IEEE 1800-2023.pdf (IEEE 1800-2023) decides what the code must do; every statement of what it requires rests on text read in the session, every statement of what deltahdl does carries the clause that judges it, nothing is inferred, what several clauses settle together counts as settled, and only a point the clauses `lrm.py related` lists leave open is filed as a 'needs decision' issue, never filled; the standard beats the linter."
metadata:
  node_type: memory
  type: feedback
  originSessionId: b425c181-0dc9-4105-9628-ad8462acdd57
  modified: 2026-12-25T23:46:40.000Z
---

# The LRM is the source of truth

Hold every change against `~/IEEE 1800-2023.pdf`, and let none conflict with what its clause says. `~/IEEE 1800-2023.pdf` is a symbolic link to IEEE 1800-2023, the SystemVerilog standard, and it decides what deltahdl implements.

**Why:** A fix made only to quiet a linter can still break conformance. Resolving compile errors, collapsing a duplicate `CoverageControl` enum and renaming VPI or DPI functions have all come up as lint work, yet the standard mandates the VPI names (`vpi_printf`, `vpi_mcd_*`) and the §40.3 coverage-control constants, so satisfying a linter by renaming them breaks the conformance the project exists to achieve. Whether a lint fix may skip its clauses is decided by the hook's token check, never by judging it harmless.

**How to apply:** Read the clauses a change rests on before making it, lint fixes included. When a linter and the standard disagree, say so rather than quietly breaking conformance.

Read the clause as well before stating what it allows, forbids or leaves open, whether in an answer, an analysis or an issue. A statement made from recollection can rest on another edition's text, or on what other tools accept, and then steers the advice built on it the wrong way.

Nothing about the standard is inferred. Every claim of what it requires, allows or forbids, in a commit, an issue, a test's expectation or an answer, rests on a sentence or syntax rule read in the session and cited by clause. deltahdl's own diagnostics, comments and code are never the source of a rule: they are what is being judged. When the standard leaves a point open, as when a general rule would have to be stretched to a case it does not cover, say it is silent there and file the point as an issue labelled 'needs decision', naming the clauses read, rather than reasoning out what it probably means or asking in the session.

Silence is claimed only after the research [[a-question-the-rules-answer-is-not-a-decision]] sets out: `lrm.py related` lists the clauses around the question, and each is read whole and weighed with the others. A case no sentence names is still settled when one clause says what the construct is and another says what holds for every such thing. Drawing that consequence from two sentences read and cited is not inferring; calling the case open is the mistake. #13280 was filed as open though §6.24.3, with the clause that makes an unpack the reverse of a pack, answers it.

**Why:** Recalling a rule is not the same as opening the clause. A fix resting on readings the text never states, such as a rule taken from deltahdl's own error message, a clause cited for a sentence it does not contain, or a rule stretched to a construct it does not name, breaks conformance while looking cited.

Such a case is filed even when the user is in the session: the wait for a person is what the label is for, the issue already carries the clauses read, and the number open is only a queue (#5570). Do not raise it again.

A finding is the gap between what deltahdl does and what a clause says, so state both, every time: in a summary, an issue title, a commit or a table row. "X is reported" or "X is checked as Y" says nothing until the cited sentence shows why that outcome is wrong, and a behaviour seen only by reading the code is called traced, not observed.

**Why:** A defect listed by behaviour alone, without the clauses that make the behaviour wrong, cannot be judged by whoever reads it.

The same holds for every statement of what deltahdl, a test or a CI run does, even in a status note written while waiting: the paragraph or item that says it also says what the clause requires there and whether deltahdl meets it. "A package-scoped array is taken as a single value" is a "so what?" until a clause, shown and cited, says what the element is due to hold.

**Why:** A plain description of behaviour has no normative word ("shall", "illegal", "the standard"), so a check that looks only for those lets it pass, and the description still says nothing until a clause judges it.

The clause is opened before anything is decided, not only before it is written down. A fix, a test's expectation or a design's legality is settled only once the clause that governs it has been shown since the last compaction. An expectation such as "this typedef should be that array type" is checked against the clause first, never taken from memory and given a citation afterwards. What deltahdl's code does is learned by tracing it, and a fact about the repository's tooling (CI, coverage, clang-tidy) needs no clause.

**Why:** The hooks check only what is written, so a decision made from memory reaches the code, the tests and the commit message as unread text, however well cited it looks. The rule names what to do and prescribes no form for the reasoning itself, as the user settled on 2026-12-22.

A clause number set beside a claim, as in "§26.3: the name binds to base::row_t", links nothing. The link is a sentence that compares: deltahdl (or a test, or a design) does Y; the subclause requires X; so deltahdl breaks, or meets, that subclause. Both halves are spelled out, X in paraphrase of the sentence shown and Y as traced or run, and the verdict follows from comparing them.

**Why:** A clause-labelled line, "§6.18 and §6.22.1 (b): …", means nothing; what counts is a sentence saying deltahdl does Y against a subclause that says to do X.

**How to apply:** Before writing a claim about the standard, print the clause with `python3 .claude/scripts/lrm.py show <clause>` (`--doc 1800.2-2020` for UVM; `search <regex>` finds where a term appears) and find the sentence. If it is not there, write that the standard does not say, and stop there. The rule's text arrives when a change's clauses are declared and with the first gh issue command, once until the context is compacted or cleared, since a memory is not always recalled, and a new `Subclause("…")` citing a clause not printed whole since the last compaction is refused. The text checks in `.claude/hooks/citations.py` run only on the message of a commit that changes `src/`, `lib/cpp/` or `test/src/`. In that message the hook refuses a clause not printed whole and a line that opens with a clause as its label. No hook checks whether a claim is written as a comparison, in a commit, an issue or an answer, and the rule holds in all of them.

**Why:** In answers and issue bodies the checks refused text about Claude's own hooks and scripts, and each refusal cleared by rewording alone, so the checks hold only where deltahdl's code changes (#9312). On 2026-12-25 the user dropped the two that looked for the words of a comparison there as well: of 14 refused messages set beside the one that went through, 3 then said more of what a clause requires, 4 had lost a sentence and 7 said the same (#14251). The same day the user agreed that only what follows a § or the word Annex is read as a clause: in the 1,020 commits made while a renamed file had switched the reading of bare numbers off, no clause was cited by its number alone, and three times such a number was a test's value (#14343). Widening the checks again is the user's call ([[rules-are-weighed-in-three-tiers]]).

`LRM_RULES` in `.claude/hooks/rules.py` states the comparison form and that the clause is opened before deciding, so both arrive with it whether or not this file is recalled.
