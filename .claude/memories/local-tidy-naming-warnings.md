---
name: local-tidy-naming-warnings
description: "Every \"invalid case style\" warning from clang-tidy fails CI, structured-binding names included since LLVM 23, and in a template no name of a binding passes; none of them is local noise"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-24T11:07:26.535Z
---

# Local tidy naming warnings

LLVM 23's clang-tidy flags the names in a structured binding as local constants in the wrong case. That covers `for (const auto& [source, expected] : …)` and the non-const `auto& [a, b]` too. So no "invalid case style for local constant" warning is noise any more: each one fails a lint-with-clang-tidy job.

In a template whose parameter decides the bound type, no name passes. Before the template is instantiated a binding counts as a plain variable, which must be in lower case; once it is instantiated the same binding counts as a constant, which must have the `k` prefix. Runs 51569886812 and 51571529883 failed on the two styles in turn.

**Why:** CI's clang-tidy flags structured bindings like any other local constant, so a binding warning in its log is a failure. Filtering out some local-constant warnings as noise also hides the plain local constants among them, each of which fails the job.

**How to apply:** When reading CI's clang-tidy output, treat every naming warning as a failure, and name structured bindings in the constant style before pushing, since clang-tidy is not run locally. In a template use no structured binding: loop over `const auto& entry` and read `entry.first` and `entry.second`. Renaming meets the check; exempting structured bindings in `etc/clang_tidy/src.yml` or `test_src.yml` would loosen a gate, which is the user's call ([[never-weakening-a-gate]], [[clang-tidy-test-config-mirrors-src]]).
