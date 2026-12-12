---
name: explanations-are-plain-prose
description: "An explanation for the user is plain paragraphs that say what each term is where it first appears, in exact words (Claude Code runs hooks on events), never a glossary, a list of definitions or unexplained internal names."
metadata:
  node_type: memory
  type: feedback
  originSessionId: da4cec46-de6b-4fcd-954f-5beb5e28d3b6
  modified: 2026-12-12T02:11:59.784Z
---

# Explanations are plain prose

When explaining something to the user, write plain paragraphs. Bring each term in where it first matters and say what it is in that sentence. Leave out internal names (files, variables, labels) unless the point needs them. Choose the exact word for who does what: Claude Code runs the hooks on events, which is neither "on their own" nor "at moments", a word that suggests time.

**Why:** On 2026-12-10 the user could not follow an account of issue 5576 that relied on terms it never explained, such as hooks, context, compaction and the ledger. They then turned down a rewrite built around a glossary because it was not prose. Finally they caught "on their own" and "moments" as wrong words that made the account confusing.

**How to apply:** Before sending an explanation, read it as someone who has never seen the code. Check that each term is explained in passing, that no definitions sit in bullets, and that each verb is accurate. Related: [[user-words-are-never-recorded-verbatim]].
