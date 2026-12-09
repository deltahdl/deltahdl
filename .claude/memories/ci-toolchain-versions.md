---
name: ci-toolchain-versions
description: "Every tool deltahdl.yml uses is its newest release, always, and every job runs on a -latest runner label, its name free of any OS version; a run that a new release turns red is left red for a later session, never a reason to hold a version back or to fix code first."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-09T12:52:28.829Z
  originSessionId: cde6f4ea-8c51-4452-9bde-aaa6f056ad4e
---

# CI toolchain versions

Every tool deltahdl.yml installs or calls is the newest release there is, at all times, and every job runs on a `-latest` runner label. A newer release moves in as soon as it is known, in a commit that changes only the version; whatever it turns red (new clang-tidy or clang-format findings, a failing GCC build, anything) stays red until a later session fixes it.

**Why:** On 2026-12-09 the user decided this after learning that LLVM had sat at 22 since August, held back because LLVM 23 raised about 930 clang-tidy findings that would skip every job behind the lint gates. Their view: CI's outcome can always be repaired in a later session, so neither a red run nor a pile of new complaints justifies an older tool or OS.

**How to apply:**

- What can resolve the newest release at run time does so: install-llvm's `major` input defaults to empty, so each run installs the newest stable LLVM from apt.llvm.org; GCC, ccache, Ninja and strace come from Homebrew on Linux, never Ubuntu's lagging archive; Python comes from setup-python with `3.x` and `check-latest`; macOS jobs select the newest stable Xcode the image holds; googletest, ctcache and pip packages resolve at run time. Two jobs that exchange compiled objects still pass `major` from one to the other within a run.
- What names a version in the file is moved to the newest the day it is found behind: every Action's major tag (GitHub offers no `@latest` ref, and a branch ref is not a release).
- Every job, in every workflow, runs on a `-latest` label: `ubuntu-latest`, or `macos-latest` for the macOS jobs. A job's name gives the OS family, the ISA and the compiler (`build-ubuntu-x86-64-gcc`, `unit-test-macos-arm64-clang`), never an OS version. The user chose this on 2026-12-09 (#5518), reversing 8226e3ef1 and the pinned `ubuntu-26.04` and `xcode-27` labels of an earlier newest-GA-image rule; that a `-latest` label can trail the newest GA image (`macos-latest` stayed on macOS 26 after `xcode-27` was GA) is accepted.
- Standard-size runners only, since `-large` and `-xlarge` are billed even here.
- Never hold a version back to keep CI green, and never make a version change wait on fixing what it flags.
- Locally, `.claude/scripts/local_build.py` compiles with Homebrew's plain `llvm` formula, the newest release, which matches CI's floating LLVM.
- The user wants this machine's tools from Homebrew, never a curl'd installer. Only what Homebrew cannot supply comes from `uv tool install` on Homebrew's Python: the assert-* tools, which have no formulae, and pylint, mypy and pytest, because CI installs PyYAML, types-PyYAML and pytest-cov beside them and a Homebrew formula's private virtualenv cannot take extra packages. Where Homebrew's formula trails a release CI resolves (Python 3.15.2 against 3.15.3 on 2026-12-09), the machine waits for `brew upgrade` rather than installing around Homebrew. Local setup is given as plain `brew` and `uv tool` commands, one per tool, with no loops, sed, exported variables or downloads; the user turned down a Brewfile in the repository on 2026-12-09.
