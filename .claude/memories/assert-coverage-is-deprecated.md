---
name: assert-coverage-is-deprecated
description: The assert-coverage gate is deprecated and its open issues no longer matter; reuse them as the issues of other problems instead of filing new ones.
metadata:
  node_type: memory
  type: project
  originSessionId: f430e06e-aec1-4bb3-b858-baf4a8bd153d
  modified: 2026-12-10T01:57:13.282Z
---

# assert-coverage is deprecated

The user said on 2026-11-30 that the `assert-coverage` job is deprecated. Its open issues, labelled `assert-coverage`, track gaps that no longer matter. The three tier gates (`assert-coverage-unit-tests`, `assert-coverage-integration-tests`, `assert-coverage-e2e-tests`) are not affected.

**Why:** The tier gates judge the same coverage. #12999 records that `assert-coverage` catches nothing they miss beyond llvm-cov's best-instantiation count.

**How to apply:** When work needs a new issue, take an open `assert-coverage` issue and give it a new title, body and labels in place of filing one, removing the `assert-coverage` label. Prefer an issue that names the same source file. The first use was splitting #13002, the dead-code list. A red `assert-coverage` job is no reason to keep an issue open, which [closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md) already allows for coverage gates.

**Enforced:** on 2026-12-09 a session filed #13003 as a fresh issue although the issue-rules reminder had just restated this rule. The user kept #13003 and asked for a mechanism that makes the rule impossible to skip. `.claude/hooks/guard_bash.py` now refuses every command that would create an issue while any issue labelled `assert-coverage` is open: `gh issue create`, the same call started through `env`, `xargs`, an interpreter or a shell, and a `gh api` call that posts to `repos/…/issues` or runs a `createIssue` mutation. The refusal lists the open ones whose titles name a file the new issue names, or else the oldest, and it also refuses when gh cannot list them. Creating an issue becomes possible again only once none is open. Per [rules-arrive-through-hooks](rules-arrive-through-hooks.md), a rule a hook can check is blocked rather than only shown.
