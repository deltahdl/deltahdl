---
name: pre-push-checks
description: "Before a push: clang-format with --style=google, files at most 1000 lines, new test files registered in their tier's CMakeLists.txt, commit subjects of 72 characters or fewer, clang-tidy limits met; after it, watch every run and fix a red one in a push of its own."
metadata:
  node_type: memory
  type: feedback
  originSessionId: fd239147-edeb-4955-a28f-f13057a6be29
  modified: 2026-12-04T19:05:00.000Z
---

# Pre-push checks

The CI run of a push is the verdict on all of deltahdl: unit tests, coverage of changed lines, clang-tidy, the sanitizer and gcc builds, the copy-paste detectors, and the integration, supplemental e2e and sv-tests runs. These checks catch what it would otherwise reject.

**Why:** Each is a job that has gone red on a push that missed it. The tree has no `.clang-format`, so `clang-format` without the flag falls back to LLVM style and rewrites whole files, while CI's `clang-format` job checks `--style=google`.

**How to apply:**

- **Before a push:**
  - format every changed C++ file, a renamed test's file included, with `clang-format -i --style=google` of CI's LLVM major (`/opt/homebrew/opt/llvm@22/bin/clang-format` while install-llvm defaults to 22; the `clang-format` on PATH is newer), and check the push's files with `--dry-run --Werror`;
  - keep files at or under 1000 lines;
  - register each new test file in its tier's `test/src/unit/CMakeLists.txt` or `test/src/integration/CMakeLists.txt` ([test-file-letter-suffixes](test-file-letter-suffixes.md));
  - keep the commit subject to 72 characters or fewer and each body paragraph on one line;
  - stay within the clang-tidy limits the touched code must meet.
- **After the push,** watch every run in the background, per [commands-run-in-the-background](commands-run-in-the-background.md), read it, and fix a red run, a compile error included, in a push of its own.
- A case's test may already be in the tree with `DISABLED_` in front of its name, per [lrm-tests-issues-are-tests-only](lrm-tests-issues-are-tests-only.md). Find out why it fails, then remove the prefix in the commit that makes it pass.
