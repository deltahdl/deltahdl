---
name: platform-builds-wait-on-the-coverage-gates
description: "The GCC, sanitizer and release jobs are parked in deltahdl.yml.bak by the user's choice since 2026-12-13; the user had the Clang builds for Ubuntu and macOS brought back on 2027-01-02, and only the user brings back the rest."
metadata:
  node_type: memory
  type: project
  modified: 2026-12-24T03:20:53.000Z
  originSessionId: 99517675-84d0-421a-930e-bc5ff6159df4
---

# GCC, sanitizer and release jobs are parked

On 2026-12-13 the user had the platform and sanitizer builds, every job that runs on them and `release` moved out of `deltahdl.yml` into `.github/workflows/deltahdl.yml.bak`, which GitHub does not run. On 2027-01-02 the user asked in #15085 for ordinary builds to be tested on `ubuntu-latest` and `macos-latest` again, so the Clang jobs of both platforms left the backup. The jobs for GCC, for the sanitizers and for the release are still in it.

**Why:** It was the user's call to stop running them, and restoring each is theirs too.

**How to apply:**

- Do not move the jobs that are left back, or propose doing so, unless the user asks. One that is adopted in `deltahdl.yml` is deleted from the backup in the same push.
- An issue whose cases sit only in a parked job closes on a clean run like any other ([[closing-an-issue-once-its-run-is-clean]]). If the jobs return and one of its cases fails, the issue is reopened.
