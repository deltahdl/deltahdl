---
name: annex-files-are-not-edited
description: "The six annex headers in src/simulator/ are never edited: a platform problem is solved outside them, and a check their text trips is changed to leave all six out, with no decision needed."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 71fdefb1-3397-48b8-838f-7c5e17be7223
  modified: 2026-12-24T03:20:53.000Z
---

# Annex files are not edited

The six annex headers in `src/simulator/` hold the text of their annexes byte for byte, and `assert-lrm-mandated-files` in `deltahdl.yml` pins each by its hash. That job can't say what to do instead of an edit:

- A platform problem is solved outside the file, from the build or from the translation unit that reads it.
- A check that the text trips is changed to leave out all six at once. It needs nobody's decision, since the pin already keeps the six to the annexes' text, so leaving them out hides none of deltahdl's own code.
- A pin changes only together with a new check of the file against the annex's printed pages, in the same commit.

**Why:** The text is the standard's, and a departure in it, however small, is a departure from the source of truth ([[lrm-source-of-truth]]).
