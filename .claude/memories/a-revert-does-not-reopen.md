---
name: a-revert-does-not-reopen
description: Reverting a commit leaves the issue it fixed closed; reopen it by hand with gh issue reopen.
metadata:
  type: project
---

# A revert does not reopen what the commit fixed

Reopen the issue by hand when a revert takes back the commit that fixed it.

**Why:** Nothing reopens an issue when the commit that fixed it is taken back. `git revert` writes a new commit, the original stays in history, and a revert message saying `Refs #N` or even naming the revert leaves `#N` closed and marked completed. The failure is quiet in both directions: the tracker shows work that was finished, the tree contains none of it, and the selector that lists open issues will never offer it again — so the next session reads a closed issue with a diagnosis comment on it and no way to arrive there.

**How to apply:** A revert is two steps. Push the revert, then `gh issue reopen <N>` with a comment saying which commit fixed it, which one took it back, and what the run said. Read the state back with `gh issue view <N> --json state`, because the revert's own message gives no evidence either way.
