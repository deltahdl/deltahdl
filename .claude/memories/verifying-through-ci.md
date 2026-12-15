---
name: verifying-through-ci
description: "Local builds and test runs are allowed through .claude/scripts/local_build.py, on a clean worktree at HEAD with stage copies laid over it; CI's run of the push still gives the verdict on the whole of deltahdl."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 84445ccd-f1b9-420f-afbd-5b1a412da9aa
  modified: 2026-12-12T17:00:28.416Z
---

# Verifying locally, then through CI

deltahdl may be compiled, its unit and integration test binaries run, and designs probed through the `deltahdl` binary on this machine. Anything in the repository may change to make that possible.

**Why:** Pushing untested work costs whole CI rounds that a quick local check saves, such as a test expectation a single local run would catch. A build in a drifting directory reports nothing true, so `local_build.py` builds `build-local/tree`, a git worktree synced to the commit, with Homebrew's unversioned LLVM, the same floating major CI installs. It never builds the main working tree, which may hold changes that are not HEAD.

**How to apply:**

- `python3 .claude/scripts/local_build.py sync --stage <stage dir>` points the worktree at HEAD and lays the stage copies over it. Use `--file src/x.cpp=<copy>` where a base name is ambiguous. Run `sync` again after every commit or stage change.
- `local_build.py test <target> <target> ... --filter '<Suite.Case>'` builds every target named in one parallel Ninja build and runs their binaries as many at a time as there are cores, each target's output in `build-local/logs/<target>.log` and a failing one's last lines shown. Name all of a change's targets in one call: a loop, `xargs` or a second call builds and runs them one after another, and the Bash guard refuses it. `build <target> ...` only builds, and `run <args>` probes a design through the `deltahdl` binary.
- `local_build.py tidy` runs clang-tidy with CI's options over every file of src/, test/ and lib/cpp/ the synced tree changes from origin/main (or `--since <rev>`, or the paths given), a changed header through its own .cpp or a file that includes it. It catches what the build does not, such as misc-include-cleaner's missing direct include. That check reads only the includes of the .cpp it lints, so `tidy` also runs `clang-include-cleaner --print=changes` on each changed header of src/ and lib/cpp/, as CI's `clang-include-cleaner-headers` job does, and fails on any include it would add or remove. It does both in a container that holds CI's toolchain (the runner's Ubuntu and g++ headers, and apt.llvm.org's LLVM), because macOS headers made it report findings CI does not have and miss ones CI does (#13027). So its findings are CI's, and each is fixed before the push. Docker must be running; `docker desktop start` starts it.
- Builds and test runs are long, so they go to the background ([commands-run-in-the-background](commands-run-in-the-background.md)).
- A local pass is evidence for the expected values and for compiling, not the verdict. Every push is still watched with `.claude/scripts/judge_run.py`, and an issue closes on CI's run ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)). Coverage, clang-tidy, the sanitizer and gcc builds, and the sv-tests runs stay CI's to judge unless checked locally on purpose.
- `pytest` for the Python scripts was always allowed.
- Keep a local run small and readable: the targets of the change's own tests. A change that reaches hundreds of targets through a widely included header runs for many minutes with nothing to show how far it has got, while CI's run shows each job's progress and result. When a change reaches more targets than a few minutes' build, push it and let CI's run be the check, and say so in the commit.
