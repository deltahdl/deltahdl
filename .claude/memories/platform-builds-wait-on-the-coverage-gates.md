---
name: platform-builds-wait-on-the-coverage-gates
description: "The platform, sanitizer and release jobs were parked in deltahdl.yml.bak on 2026-12-13 by the user's choice; only the user brings them back, and nothing waits on them."
metadata:
  node_type: memory
  type: project
  modified: 2026-12-24T03:20:53.000Z
  originSessionId: 99517675-84d0-421a-930e-bc5ff6159df4
---

# Platform and release jobs are parked

On 2026-12-13 the user had the platform and sanitizer builds, every job that runs on them and `release` moved out of `deltahdl.yml` into `.github/workflows/deltahdl.yml.bak`, which GitHub does not run.

**Why:** It was the user's call to stop running them, and restoring them is theirs too.

**How to apply:**

- Do not move the jobs back, or propose doing so, unless the user asks.
- An issue whose cases sit only in a parked job closes on a clean run like any other ([[closing-an-issue-once-its-run-is-clean]]). If the jobs return and one of its cases fails, the issue is reopened.
