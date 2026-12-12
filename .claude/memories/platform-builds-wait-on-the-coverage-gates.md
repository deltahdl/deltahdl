---
name: platform-builds-wait-on-the-coverage-gates
description: "The five platform and sanitizer builds run only once the coverage gates they need pass, even while those gates fail on every run; #2940 and #9112 record this ordering, so it is not raised again; nothing else waits on those jobs, and an issue whose cases sit in them closes on a CLEAN run like any other."
metadata:
  node_type: memory
  type: project
  modified: 2026-12-12T17:00:06.113Z
  originSessionId: 99517675-84d0-421a-930e-bc5ff6159df4
---

# Platform builds wait on the coverage gates

In `.github/workflows/deltahdl.yml`, `build-asan-ubsan`, `build-tsan`, `build-macos-arm64-clang`, `build-ubuntu-x86-64-clang` and `build-ubuntu-x86-64-gcc` need the three tier coverage gates, `assert-coverage-unit-tests`, `assert-coverage-integration-tests` and `assert-coverage-e2e-tests`, as well as `cache-googletest`. Every platform unit, integration, end-to-end and sv-tests job, and `release`, waits on those builds. The ordering stays even while the coverage gates are red on every run, so that no sanitizer, gcc or macOS test runs at all.

**Why:** The platform runs are worth their cost only once coverage is complete. The user's decision to keep this ordering is recorded on #2940 and #9112.

**How to apply:**

- Do not propose, file or ask about running the platform builds ahead of the coverage gates, or about dropping a gate from their `needs`. This memory answers that question ([[a-question-the-rules-answer-is-not-a-decision]]).
- Gate nothing else on those jobs. An issue whose cases sit in a platform job skipped behind the gates is closed on a run the judge calls CLEAN, like any other ([[closing-an-issue-once-its-run-is-clean]]); it is not held open, linked as blocked, or left waiting for the gates to pass. If a later run in which the platform jobs do run shows one of its cases failing, the issue is reopened.

**Why nothing else waits on them:** An issue whose fix has landed, and whose every case in a job that ran has passed, has no work left. Holding it open for jobs that cannot run until every gate passes only makes the loop prompt on it again and again, and a run whose only failures are the three tier gates and `assert-cpp-definition-is-used-report` is a success.
