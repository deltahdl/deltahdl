---
name: platform-builds-wait-on-the-coverage-gates
description: "The platform and sanitizer jobs and release no longer run: on 2026-12-13 the user parked them in .github/workflows/deltahdl.yml.bak (19de74257); before that they waited on the coverage gates (#2940, #9112); an issue whose cases sit only in them closes on a CLEAN run like any other."
metadata:
  node_type: memory
  type: project
  modified: 2026-12-14T02:13:23.167Z
  originSessionId: 99517675-84d0-421a-930e-bc5ff6159df4
---

# Platform and release jobs are parked

On 2026-12-13 the user had the five platform and sanitizer builds (`build-asan-ubsan`, `build-tsan`, `build-macos-arm64-clang`, `build-ubuntu-x86-64-clang`, `build-ubuntu-x86-64-gcc`), every unit, integration, sv-tests and supplemental end-to-end job that runs on them, and `release` moved out of `.github/workflows/deltahdl.yml` into `.github/workflows/deltahdl.yml.bak` (commit 19de74257). GitHub runs only `.yml` and `.yaml` workflow files, so none of those jobs runs; `prune-ccache` stopped waiting on the builds. Before the move they ran only once the three tier coverage gates passed, an ordering the user kept on #2940 and #9112.

**Why:** It was the user's call to stop running them; restoring them is theirs too.

**How to apply:**

- Do not move the jobs back, or propose doing so, unless the user asks. Do not ask about the old ordering behind the coverage gates either ([[a-question-the-rules-answer-is-not-a-decision]]).
- Gate nothing on those jobs. An issue whose cases sit only in a parked job closes on a run the judge calls CLEAN, like any other ([[closing-an-issue-once-its-run-is-clean]]); if the jobs return and a run shows one of its cases failing, the issue is reopened.
