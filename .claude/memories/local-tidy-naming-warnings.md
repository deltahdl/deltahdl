---
name: local-tidy-naming-warnings
description: "Every \"invalid case style for local constant\" warning from clang-tidy fails CI, structured-binding names included since LLVM 23; none of them is local noise"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-09T15:22:21.047Z
---

# Local tidy naming warnings

LLVM 23's clang-tidy flags the names in a structured binding as local constants in the wrong case, both locally and in CI. That covers `for (const auto& [source, expected] : …)` and the non-const `auto& [a, b]` too. So no "invalid case style for local constant" warning is noise any more: each one fails a lint-with-clang-tidy job.

**Why:** Until LLVM 23, CI's clang-tidy left structured bindings alone and only the local Homebrew build flagged them, so this memory told Claude to drop those warnings when reading local output. Run 48332832890 of 0473225ef was the first since LLVM 23 in which the src lint shards ran. They reported 948 structured-binding names in `src/`, every naming finding of that run. Earlier, f6533a969 went red because four plain local constants had been filtered out with the binding warnings.

**How to apply:** When reading clang-tidy output, local or from CI, treat every local-constant naming warning as a CI failure. Renaming meets the check; exempting structured bindings in `etc/clang_tidy/src.yml` or `test_src.yml` would loosen a gate, which is the user's call ([[never-weakening-a-gate]], [[clang-tidy-test-config-mirrors-src]]). Related: [[a-skipped-test-job-shows-nothing]].
