---
name: fetching-a-large-job-log
description: "A job log of several megabytes, or one holding terminal escape sequences, comes through curl against the jobs logs endpoint, not gh."
metadata:
  node_type: memory
  type: reference
  originSessionId: 7df1f3dc-8823-463b-824a-ed8176da3905
  modified: 2026-11-29T18:34:50.138Z
---

# Fetching a large job log

Download a coverage gate's job log with `curl -sSL -H "Authorization: Bearer $(gh auth token)" -o <file> https://api.github.com/repos/deltahdl/deltahdl/actions/jobs/<id>/logs`, then search the file.

**Why:** the tier coverage gates print one annotation per gap, which makes logs of several megabytes. For them `gh run view --job <id> --log` stops with a stream error and prints nothing. `gh api …/jobs/<id>/logs` refuses because the log holds terminal escape sequences, and redirecting its output leaves an empty file. curl writes the whole log as it is.

**How to apply:** use curl for any job log that `gh` fails to return, and read it with `grep -a`, since the escape sequences make grep treat the file as binary. The rest of reading a run is in [reading-a-ci-run](reading-a-ci-run.md).
