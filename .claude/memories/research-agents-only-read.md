---
name: research-agents-only-read
description: "Any agent type may be started, and the hooks hold every agent to reading (Read, Grep, Glob, WebFetch, read-only Bash); what an agent reports is a lead, never evidence, so each place it names is opened and each clause shown in the main session before a claim, test or fix rests on it."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 44db8656-0feb-4e4a-ac75-00c18d8bd050
  modified: 2026-12-12T17:00:08.415Z
---

# An agent only reads

The main session may hand read-only work to an agent of any type. Examples: the `researcher` agent (`.claude/agents/researcher.md`) searching all of test/ for a construct, tracing a code path or listing every caller of a function; the `web-fetch` agent reading a tool's documentation page.

`.claude/hooks/guard_agent.py` refuses:

- any isolation, since an agent must run here for the hooks to see its calls;
- any agent tool call that is not Read, Grep, Glob, WebFetch or a read-only Bash command.

The other hooks ignore an agent's calls. So an agent's `lrm.py show` does not count as read in this session's citation ledger.

**Why:** Large searches fill the main context and bring compaction sooner, and each compaction clears the ledger and the declarations; an agent's reading stays out of the main context (#5532). Any agent type may read, so the web-fetch agent can open a documentation page, the only way this session reads one.

**How to apply:**

- An agent's report is a lead. Before a claim, a test's expectation or a fix rests on a finding, open the place it names and show the clause in this session ([[lrm-source-of-truth]], [[searching-for-a-test-before-adding-one]]).
- Edits, commits, pushes and `gh` writes stay in this session.
- Letting an agent do more than read loosens a hook, so it is the user's call ([[rules-are-weighed-in-three-tiers]]).
