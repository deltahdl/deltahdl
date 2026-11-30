---
name: allowlist-entries-rest-on-a-reading
description: "A path joins the allowlist under etc/ only for the one kind of reason that list admits, and the reading that shows it goes in the commit message that adds the line, never in the list."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 71fdefb1-3397-48b8-838f-7c5e17be7223
  modified: 2026-11-08T03:42:51.187Z
---

# What an allowlist entry rests on

One list under `etc/` lets a job in `.github/workflows/deltahdl.yml` pass what it would otherwise refuse, and it admits one kind of reason only:

- **`etc/elaborator_stmt_link_allowlist.txt`**, read by `assert-no-hand-written-stmt-link-lists`, which reports a file under `src/elaborator/` that names `then_branch`, `else_branch` or `for_body` itself. A file is listed only when its walk has to know which link a child came from, which `ForEachChildStmt` does not say, or when it is `src/elaborator/elaborator_validate_internal.h`, where the links are walked for every other caller.

An entry is the bare path, with no comment beside it, per [no-comments-in-any-file](no-comments-in-any-file.md).

**Why:** A reason written beside an entry cites line numbers and issues that move as the code changes, and no job reads it, so it goes stale unseen. A commit message stays fixed to the change that made the reason true.

**How to apply:** Before adding a line, read the code that justifies it: print the lines of the walk that tell one link from another. Give that reading in the commit message that adds the line, citing file and line. For a filed defect, the issue names the entry and says to delete it in the commit that fixes the defect. The job also fails on a listed path it no longer reports, so the change that makes an entry unnecessary deletes it in the same commit.
