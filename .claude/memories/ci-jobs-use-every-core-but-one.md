---
name: ci-jobs-use-every-core-but-one
description: "Every CI job that can use several threads uses the free GitHub-hosted runner's cores minus one, worked out on the runner; a tool that cannot is named to the user"
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-19T00:00:00.000Z
---

# CI jobs use every core but one

Every job of every workflow that can be split across threads or processes runs on the number of cores a free GitHub-hosted runner has, minus one. The step works the number out where it runs, `$(( $(nproc) - 1 ))` on Linux and `$(( $(getconf _NPROCESSORS_ONLN) - 1 ))` where `nproc` is missing, so it never holds a fixed count.

**Why:** On 2026-12-19 the user asked that every job that can be multithreaded be so, at one below the free runner's core count.

**How to apply:**

- A new step that compiles, lints, tests, scans or packs passes the number to the tool's own option, or splits its files with `xargs -P`. Output of parallel work is kept apart and printed whole ([[ci-shows-all-output]]).
- Work split this way must give the result it gave on one core. Cases that write one fixed path take a CTest resource lock, and a trace that tells cases apart by order is split into one process and one trace per share.
- Pylint stays on one core until dill releases a version that works on Python 3.15, since its `--jobs` fails there; PMD's copy-paste detector has no such option. When either changes, give it the number too.
