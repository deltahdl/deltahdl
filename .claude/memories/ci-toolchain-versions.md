---
name: ci-toolchain-versions
description: "Every tool deltahdl.yml uses, and the image of every job whose name states a platform, is its newest release, always, while a job naming no platform runs on ubuntu-latest; a run that a new release turns red is left red for a later session, never a reason to hold a version back or to fix code first."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-09T12:48:36.030Z
  originSessionId: cde6f4ea-8c51-4452-9bde-aaa6f056ad4e
---

# CI toolchain versions

Every tool deltahdl.yml installs or calls, and the runner image of every job whose name states a platform, is the newest release there is, at all times. A job whose name states no platform runs on `ubuntu-latest`. A newer release moves in as soon as it is known, in a commit that changes only the version; whatever it turns red (new clang-tidy or clang-format findings, a failing GCC build, anything) stays red until a later session fixes it.

**Why:** On 2026-12-09 the user decided this after learning that LLVM had sat at 22 since August, held back because LLVM 23 raised about 930 clang-tidy findings that would skip every job behind the lint gates. Their view: CI's outcome can always be repaired in a later session, so neither a red run nor a pile of new complaints justifies an older tool or OS.

**How to apply:**

- What can resolve the newest release at run time does so: install-llvm's `major` input defaults to empty, so each run installs the newest stable LLVM from apt.llvm.org; GCC, ccache, Ninja and strace come from Homebrew on Linux, never Ubuntu's lagging archive; Python comes from setup-python with `3.x` and `check-latest`; macOS jobs select the newest stable Xcode the image holds; googletest, ctcache and pip packages resolve at run time. Two jobs that exchange compiled objects still pass `major` from one to the other within a run.
- What names a version in the file is moved to the newest the day it is found behind: every Action's major tag (GitHub offers no `@latest` ref, and a branch ref is not a release), and the runner label of every job whose name states a platform (the `ubuntu-26-04` jobs on `ubuntu-26.04`, the `macos-27` jobs on `xcode-27`), which names that platform's newest GA image, the job renamed with it. A `-latest` label lags (`macos-latest` stayed on macOS 26 after `xcode-27` was GA), so a platform-named job never takes one.
- A job whose name states no platform runs on `ubuntu-latest`, in every workflow. The user chose this on 2026-12-09 (#5518), after 8226e3ef1 had moved 73 such jobs to `ubuntu-26.04` under the newest-image rule; that `ubuntu-latest` may trail the newest GA image is accepted.
- Standard-size runners only, since `-large` and `-xlarge` are billed even here.
- Never hold a version back to keep CI green, and never make a version change wait on fixing what it flags.
- Locally, `.claude/scripts/local_build.py` compiles with Homebrew's plain `llvm` formula, the newest release, which matches CI's floating LLVM.
- The user wants this machine's tools from Homebrew, never a curl'd installer. Only what Homebrew cannot supply comes from `uv tool install` on Homebrew's Python: the assert-* tools, which have no formulae, and pylint, mypy and pytest, because CI installs PyYAML, types-PyYAML and pytest-cov beside them and a Homebrew formula's private virtualenv cannot take extra packages. Where Homebrew's formula trails a release CI resolves (Python 3.15.2 against 3.15.3 on 2026-12-09), the machine waits for `brew upgrade` rather than installing around Homebrew. Local setup is given as plain `brew` and `uv tool` commands, one per tool, with no loops, sed, exported variables or downloads; the user turned down a Brewfile in the repository on 2026-12-09.
