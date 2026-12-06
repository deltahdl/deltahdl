---
name: verifying-through-ci
description: "Nothing is built or run locally: no build, no unit test, and no probe through the deltahdl binary; a change is pushed and CI's run gives the verdict."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 84445ccd-f1b9-420f-afbd-5b1a412da9aa
  modified: 2026-12-06T02:56:53.000Z
---

# Verifying through CI

Nothing is compiled or run locally. That means no build in `build-check/` or anywhere else, no unit test binary, and no probe of a design through the `deltahdl` binary. A change is committed and pushed, and the CI run is the verdict on all of it: the unit tests, coverage of changed lines, clang-tidy, the sanitizer and gcc builds, the copy-paste detectors, and the integration, supplemental e2e and sv-tests runs.

**Why:** The user does not want anything built on the local machine. A local build holds the session for minutes to hours, and a local tree can drift from CI's setup unnoticed. When `build-check/` was reconfigured with the system compiler and no coverage flags, every local check after that reported nothing true. A run also answers quickly: its two hundred-odd jobs run side by side across sharded runners, so a clang-tidy failure comes back within minutes of the push and the whole verdict in under half an hour. Fewer runs come from fewer red runs, through the commit and push hooks and through reading the change ([rules-arrive-through-hooks](rules-arrive-through-hooks.md)), never from building before a push.

**How to apply:**

- **A src change of any size** is pushed once traced through the code, even though CI is the first place it compiles; a red run it causes, a compile error included, is fixed in a push of its own. The user chose this over a local compile-only check.
- **After the push,** watch its runs with `.claude/scripts/judge_run.py` in the background, per [commands-run-in-the-background](commands-run-in-the-background.md), and act on its verdict.
- **Coverage** of changed src lines is read from CI's coverage report, not from a local profile.
- Running Python tests with `pytest` compiles nothing and stays allowed.
