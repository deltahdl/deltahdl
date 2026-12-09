---
name: research-agents-only-read
description: "Read-only research may go to the researcher agent, which hooks hold to reading; what it reports is a lead, never evidence, so each place it names is opened and each clause shown in the main session before a claim, test or fix rests on it."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 44db8656-0feb-4e4a-ac75-00c18d8bd050
  modified: 2026-12-09T13:54:43.655Z
---

# A research agent only reads

The main session may hand read-only research to the `researcher` agent (`.claude/agents/researcher.md`). Examples: searching all of test/ for a construct, tracing a code path, listing every caller of a function.

`.claude/hooks/guard_agent.py` refuses:

- any other agent type, and any isolation;
- any agent tool call that is not Read or a read-only Bash command.

The other hooks ignore an agent's calls. So an agent's `lrm.py show` does not count as read in this session's citation ledger.

**Why:** On 2026-12-09 the user decided #5532 and allowed the Agent tool for read-only research. Before that, large searches filled the main context and brought compaction sooner, and each compaction clears the ledger and the declarations.

**How to apply:**

- An agent's report is a lead. Before a claim, a test's expectation or a fix rests on a finding, open the place it names and show the clause in this session ([[lrm-source-of-truth]], [[searching-for-a-test-before-adding-one]]).
- Edits, commits, pushes and `gh` writes stay in this session.
- Letting an agent do more loosens a hook, so it is the user's call ([[rules-are-weighed-in-three-tiers]]).
