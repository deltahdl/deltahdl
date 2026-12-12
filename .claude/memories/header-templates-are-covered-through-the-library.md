---
name: header-templates-are-covered-through-the-library
description: a unit test that instantiates a src/ header template with its own lambda or type earns no coverage from the tier gates, which read only libdeltahdl.so; reach the guard through a library caller
metadata:
  node_type: memory
  type: feedback
  originSessionId: 0ce081b6-fd14-4da5-87da-08ca53aae436
  modified: 2026-12-12T02:11:14.131Z
---

# Header templates are covered through the library

`assert-coverage-unit-tests` and `assert-coverage-integration-tests` run `llvm-cov export` over `libdeltahdl.so` only, and `assert-coverage-e2e-tests` over the `deltahdl` program restricted to `src/main.cpp`. A unit test that calls a template from a `src/` header with a lambda or type of its own instantiates that template in the test binary, which no gate reads, so the branches the test takes stay uncovered. An exported non-template function the test calls is the library's own copy and does count.

**Why:** the gates count only what the library and the program's own file run, so a guard in a header template is covered only when one of the library's own instantiations takes it. `scripts/assert_coverage_of_each_tier` counts a line or a branch side as reached when any instantiation of the template reaches it (`line_gaps` and `branch_gaps`). The rule that a single instantiation had to reach them all was llvm-cov's file summary, which only the deprecated `assert-coverage` job enforced; #12999 removed that job, so the rule no longer applies.

**How to apply:** to cover a guard in a header template, find the library function that instantiates it and drive that with inputs that reach the guard; a direct call is a behaviour test, not a coverage one. Related: [verifying-through-ci](verifying-through-ci.md), [a-braced-case-leaves-an-uncovered-brace](a-braced-case-leaves-an-uncovered-brace.md).
