---
name: tools-run-in-docker
description: "Compilers, build tools, formatters and linters the repository uses run in a container under Docker Desktop, never from an installation on the Mac, and none is installed on the Mac again without the user's word."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 76a6de72-cfce-4680-bbe5-97295de3133e
  modified: 2026-12-30T13:54:48.750Z
---

# Tools run in Docker

Every tool the repository uses for building, testing, formatting or linting runs in a container under Docker Desktop: clang and gcc, CMake, Ninja, clang-format, yamllint, pdftohtml, the Python the scripts need, and any other of the kind. A tool that turns out to be missing goes into the image, not onto the Mac.

**Why:** On 2026-12-30 the user removed these tools from the Mac and said that they are to run in Docker Desktop from then on. Homebrew's Python 3.15 went with them, and every hook of `.claude/hooks/` crashed at its start until the user installed it again the same day, since they need Python 3.14 or later and Claude Code lets a call through when a hook crashes.

**How to apply:** Never answer a missing program with `brew install`, `pip install` or `uv python install` on the Mac; ask the user first when something can only run there, as the hooks do. When `python3 --version` is below 3.14, no guard is at work: edit, commit and push nothing of deltahdl, and say so. `local_build.py`, `lrm.py` and the commit hook take their tools from the image `deltahdl-tools` (`.claude/scripts/container/Dockerfile`) by themselves. What may be run at all is unchanged: [[verifying-through-ci]] still leaves clang-tidy, the assert-* checks and the hooks' linters to CI.
