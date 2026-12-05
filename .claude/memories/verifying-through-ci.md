---
name: verifying-through-ci
description: "Nothing is built or run locally: no build, no unit test, and no probe through the deltahdl binary; a change is pushed and CI's run gives the verdict."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 84445ccd-f1b9-420f-afbd-5b1a412da9aa
  modified: 2026-12-04T20:00:00.000Z
---

# Verifying through CI

Nothing is compiled or run locally. That means no build in `build-check/` or anywhere else, no unit test binary, and no probe of a design through the `deltahdl` binary. A change is committed and pushed, and the CI run is the verdict on all of it: the unit tests, coverage of changed lines, clang-tidy, the sanitizer and gcc builds, the copy-paste detectors, and the integration, supplemental e2e and sv-tests runs.

**Why:** The user does not want anything built on the local machine. A local build holds the session for minutes to hours, and a local tree can drift from CI's setup unnoticed. When `build-check/` was reconfigured with the system compiler and no coverage flags, every local check after that reported nothing true.

**How to apply:**

- **Before a push,** check by reading, not running:
  - trace the code each new test reaches, and the reason it fails without the fix;
  - format every changed C++ file, a renamed test's file included, with `clang-format -i --style=google` of CI's LLVM major (`/opt/homebrew/opt/llvm@22/bin/clang-format` while install-llvm defaults to 22; the `clang-format` on PATH is newer), and check the push's files with `--dry-run --Werror`; this compiles nothing; the tree has no `.clang-format`, so without the flag the tool falls back to LLVM style and rewrites whole files, while CI's `clang-format` job checks `--style=google`;
  - keep files at or under 1000 lines;
  - register each new test file in its tier's `test/src/unit/CMakeLists.txt` or `test/src/integration/CMakeLists.txt`;
  - keep the commit subject to 72 characters or fewer and each body paragraph on one line;
  - stay within the clang-tidy limits the touched code must meet.
- **A src change of any size** is pushed once traced through the code, even though CI is the first place it compiles; a red run it causes, a compile error included, is fixed in a push of its own. The user chose this over a local compile-only check.
- **After the push,** watch every run in the background, per [commands-run-in-the-background](commands-run-in-the-background.md), read it, and fix a red run.
- **Coverage** of changed src lines is read from CI's coverage report, not from a local profile.
- Running Python tests with `pytest` compiles nothing and stays allowed.
