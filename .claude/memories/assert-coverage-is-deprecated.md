---
name: assert-coverage-is-deprecated
description: The assert-coverage gate is deprecated and its open issues no longer matter; reuse them as the issues of other problems instead of filing new ones.
metadata:
  node_type: memory
  type: project
  originSessionId: f430e06e-aec1-4bb3-b858-baf4a8bd153d
  modified: 2026-11-30T13:53:09.799Z
---

# assert-coverage is deprecated

The user said on 2026-11-30 that the `assert-coverage` job is deprecated. Its open issues, labelled `assert-coverage`, track gaps that no longer matter. The three tier gates (`assert-coverage-unit-tests`, `assert-coverage-integration-tests`, `assert-coverage-e2e-tests`) are not affected.

**Why:** The tier gates judge the same coverage. #12999 records that `assert-coverage` catches nothing they miss beyond llvm-cov's best-instantiation count.

**How to apply:** When work needs a new issue, take an open `assert-coverage` issue and give it a new title, body and labels in place of filing one. Prefer an issue that names the same source file. The first use was splitting #13002, the dead-code list. A red `assert-coverage` job is no reason to keep an issue open, which [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md) already allows for coverage gates.
