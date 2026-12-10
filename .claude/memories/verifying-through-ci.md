---
name: verifying-through-ci
description: "Local builds and test runs are allowed through .claude/scripts/local_build.py, on a clean worktree at HEAD with stage copies laid over it; CI's run of the push still gives the verdict on the whole of deltahdl."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 84445ccd-f1b9-420f-afbd-5b1a412da9aa
  modified: 2026-12-10T12:55:00.000Z
---

# Verifying locally, then through CI

On 2026-12-08 the user lifted the ban on local work: deltahdl may now be compiled, its unit and integration test binaries run, and designs probed through the `deltahdl` binary on this machine. Anything in the repository could change to make that possible. The earlier rule kept everything for CI.

**Why:** Pushing untested work cost whole CI rounds, which a quick local check could have saved. One red run came from reading a coverage report's column wrongly, and several came from test expectations that a single local run would have caught. The old reason against local builds no longer applies, because builds no longer happen in a drifting directory. `build-check/` was once reconfigured with the system compiler and then reported nothing true. `local_build.py` instead builds `build-local/tree`, a git worktree synced to the commit, with Homebrew's unversioned LLVM, the same floating major CI installs. It never builds the main working tree, which may hold changes that are not HEAD.

**How to apply:**

- `python3 .claude/scripts/local_build.py sync --stage <stage dir>` points the worktree at HEAD and lays the stage copies over it. Use `--file src/x.cpp=<copy>` where a base name is ambiguous. Run `sync` again after every commit or stage change.
- `local_build.py test <target> --filter '<Suite.Case>'` builds one test target and runs it. `build <target> ...` only builds, and `run <args>` probes a design through the `deltahdl` binary.
- Builds and test runs are long, so they go to the background ([commands-run-in-the-background](commands-run-in-the-background.md)).
- A local pass is evidence for the expected values and for compiling, not the verdict. Every push is still watched with `.claude/scripts/judge_run.py`, and an issue closes on CI's run ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)). Coverage, clang-tidy, the sanitizer and gcc builds, and the sv-tests runs stay CI's to judge unless checked locally on purpose.
- `pytest` for the Python scripts was always allowed.
- Keep a local run small and readable: the targets of the change's own tests. On 2026-12-10 a check of four lint fixes reached 336 test targets through a widely included header and ran for many minutes with nothing to show how far it had got; the user had it stopped and the change pushed, because CI's run shows each job's progress and result. When a change reaches more targets than a few minutes' build, push it and let CI's run be the check, and say so in the commit.
