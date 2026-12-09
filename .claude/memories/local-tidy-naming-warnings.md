---
name: local-tidy-naming-warnings
description: "Which \"invalid case style for local constant\" warnings from the local clang-tidy are noise and which fail CI"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-09T05:33:40.940Z
---

# Local tidy naming warnings

The local Homebrew clang-tidy flags the names in a structured binding (`for (const auto& [source, expected] : …)`) as local constants in the wrong case. CI's clang-tidy does not, and more than a hundred test files at HEAD use that form. Every other "invalid case style for local constant" warning is real: a plain `const std::string cls = …` in a test fails `lint-tests-with-clang-tidy` and needs `kCamelCase`.

**Why:** f6533a969 went red on shard 07 because four plain local constants were filtered out with the structured-binding noise. The lint failure also skipped every unit-test job, so the run showed nothing about the tests.

**How to apply:** When reading local tidy output, drop only the naming warnings whose line is a structured binding. Rename every other flagged local constant before pushing. Related: [[a-skipped-test-job-shows-nothing]], [[clang-tidy-test-config-mirrors-src]].
