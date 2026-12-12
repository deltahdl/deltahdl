---
name: platform-builds-wait-on-the-coverage-gates
description: "The five platform and sanitizer builds run only once the coverage gates they need pass, even while those gates fail on every run; the user kept this ordering on #2940 and again on #9112, so it is not raised again, and an issue whose cases run only in those jobs stays open until the gates pass."
metadata:
  node_type: memory
  type: project
  modified: 2026-12-12T02:30:00.000Z
  originSessionId: 99517675-84d0-421a-930e-bc5ff6159df4
---

# Platform builds wait on the coverage gates

In `.github/workflows/deltahdl.yml`, `build-asan-ubsan`, `build-tsan`, `build-macos-arm64-clang`, `build-ubuntu-x86-64-clang` and `build-ubuntu-x86-64-gcc` need the three tier coverage gates, `assert-coverage-unit-tests`, `assert-coverage-integration-tests` and `assert-coverage-e2e-tests`, as well as `cache-googletest`; until #12999 removed the deprecated `assert-coverage` job ([[assert-coverage-is-deprecated]]) they needed that job instead. Every platform unit, integration, end-to-end and sv-tests job, and `release`, waits on those builds. The ordering stays even while the coverage gates are red on every run, so that no sanitizer, gcc or macOS test runs at all.

**Why:** The user has settled this twice. #2940 was closed on 2026-08-02 keeping the ordering, on the grounds that the platform runs are worth their cost only once coverage is complete. On 2026-12-11 #9112 asked again, recommending that the builds wait only on `cache-googletest`, because nothing had run on the platforms since at least 2026-12-09 and the fixes for #5504, #5505 and #5508 could not be shown. The user chose to keep the ordering.

**How to apply:**

- Do not propose, file or ask about running the platform builds ahead of the coverage gates, or about dropping a gate from their `needs`. This memory answers that question ([[a-question-the-rules-answer-is-not-a-decision]]).
- An issue whose cases run only in those jobs stays open, its cases unticked, until a run with every gate passing shows them ([[closing-an-issue-once-its-run-is-clean]], [[a-skipped-test-job-shows-nothing]]). #5504, #5505 and #5508 were the first; they were linked as blocked by #12999 while the builds still needed `assert-coverage` ([[a-blocking-issue-is-linked-on-github]]), and they now wait on the tier gates.
