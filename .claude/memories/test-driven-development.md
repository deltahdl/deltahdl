---
name: test-driven-development
description: "Write the tests first, C++ ones checked by CI rather than a local build; a Python test lands in the same commit as the code it covers, which pytest --cov-fail-under=100 enforces, and a C++ unit test lands with its fix, except for an lrm-tests issue, which lands tests alone."
metadata:
  node_type: memory
  type: feedback
  originSessionId: b425c181-0dc9-4105-9628-ad8462acdd57
  modified: 2026-11-29T01:18:20.898Z
---

# Test-driven development

Write the tests first, then the production code that makes them pass.

**Why:** This repository does TDD, and it is enforced structurally. Each Python script and library module has a `test-<name>` job in `.github/workflows/deltahdl.yml` that runs `pytest --cov-fail-under=100` over its tests whenever its code changed ([script-tests-run-only-on-untested-code](script-tests-run-only-on-untested-code.md)), so a commit that adds production code without matching unit tests fails on push, and there is no pull-request buffer to catch it first.

**How to apply:** Each test goes in the tier of the test pyramid that matches what it uses ([the-standard-test-pyramid-defines-the-tiers](the-standard-test-pyramid-defines-the-tiers.md)). A unit test uses no real file, other program, shared library or network connection. A test whose subject uses one of them is an integration test. Only a run of the whole program as a person starts it, with nothing replaced, is an end-to-end test, so a library module has no end-to-end tests of its own. For every change in `lib/python/`, `scripts/`, or their `test/` trees, write the tests, in the tier each belongs to, before the implementation and in the same commit. For Python, test-first is a local red-green loop with `pytest`: run the new test before the code it covers and read its failure, which has to be the one the change sets out to fix, then write the code and run it again. A C++ change is never built locally ([verifying-through-ci](verifying-through-ci.md)): its tests are written before the src change, the reason each fails without the fix is traced through the code, and the CI run of the push shows them pass. A C++ unit test goes under `test/src/unit/`, registered with `add_unit_test` in `test/src/unit/CMakeLists.txt`. A C++ integration test goes under `test/src/integration/`, registered with `add_integration_test` in `test/src/integration/CMakeLists.txt`. Each tier's file builds only the sources in its own folder, and CI runs a tier by pointing CTest at that folder's build directory, so the folder alone decides a test's tier. A trace in CI fails any unit case that touches a file, starts a program, loads a library or opens a socket, and any integration case that does none of these. Another fails any supplemental end-to-end case under `test/src/e2e/` during which `build/src/deltahdl` never starts, or starts with `LD_PRELOAD` set. A C++ test lands in the same commit as its src change, and no src line lands uncovered. Only an `lrm-tests` issue lands tests without a src change ([lrm-tests-issues-are-tests-only](lrm-tests-issues-are-tests-only.md)).
