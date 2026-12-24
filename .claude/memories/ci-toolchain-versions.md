---
name: ci-toolchain-versions
description: "Every tool deltahdl.yml uses is its newest release, always, and every job runs on a -latest runner label, its name free of any OS version; a run that a new release turns red is left red for a later session, never a reason to hold a version back or to fix code first."
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-24T03:20:53.000Z
  originSessionId: cde6f4ea-8c51-4452-9bde-aaa6f056ad4e
---

# CI toolchain versions

Every tool deltahdl.yml installs or calls is the newest release there is, at all times, and every job runs on a `-latest` runner label. A newer release moves in as soon as it is known, in a commit that changes only the version; whatever it turns red (new clang-tidy or clang-format findings, a failing GCC build, anything) stays red until a later session fixes it.

**Why:** CI's outcome can always be repaired in a later session, so neither a red run nor a pile of new complaints justifies an older tool or OS, and a version held back to keep CI green tends to stay behind for months.

**How to apply:**

- What names a version in the file is moved to the newest the day it is found behind: every Action's major tag (GitHub offers no `@latest` ref, and a branch ref is not a release).
- Every job, in every workflow, runs on a `-latest` label: `ubuntu-latest`, or `macos-latest` for the macOS jobs. A job's name gives the OS family, the ISA and the compiler (`build-ubuntu-x86-64-gcc`, `unit-test-macos-arm64-clang`), never an OS version (#5518 records this). That a `-latest` label can trail the newest GA image is accepted; no job pins a versioned label to catch up.
- Standard-size runners only, since `-large` and `-xlarge` are billed even here.
- Never hold a version back to keep CI green, and never make a version change wait on fixing what it flags.
- The user wants this machine's tools from Homebrew, never a curl'd installer. Only what Homebrew cannot supply comes from `uv tool install` on Homebrew's Python: the assert-* tools, which have no formulae, and pylint, mypy and pytest, because CI installs PyYAML, types-PyYAML and pytest-cov beside them and a Homebrew formula's private virtualenv cannot take extra packages. Where Homebrew's formula trails a release CI resolves, the machine waits for `brew upgrade` rather than installing around Homebrew. Local setup is given as plain `brew` and `uv tool` commands, one per tool, with no loops, sed, exported variables or downloads, and no Brewfile goes in the repository.
