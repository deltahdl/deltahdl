---
name: tools-run-in-docker
description: "Docker Desktop on this machine is for what deltahdl.yml covers, deltahdl's own builds, tests and formatting, and every other check is left to CI; no such tool is installed on the Mac again without the user's word."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 76a6de72-cfce-4680-bbe5-97295de3133e
  modified: 2026-12-30T13:54:48.750Z
---

# Tools run in Docker

What `deltahdl.yml` covers is all that runs in a container under Docker Desktop: building deltahdl, its test targets, a design tried by hand, and clang-format. `lrm.py` takes its tools from the same image. A tool that turns out to be missing for these goes into the image, not onto the Mac.

Everything else is left to CI and not run here, in a container or outside one. That is above all what `claude_hooks.yml` and the other workflows of `.claude/` check: the tests of the hooks and scripts, their coverage, mypy, pylint, jscpd, markdownlint and the assert-* programs. No script that gathers such checks is written or kept in the scratchpad.

**Why:** On 2026-12-30 the user removed these tools from the Mac and said that they are to run in Docker Desktop from then on. Homebrew's Python 3.15 went with them, and every hook of `.claude/hooks/` crashed at its start until the user installed it again the same day, since they need Python 3.14 or later and Claude Code lets a call through when a hook crashes. On 2026-12-31 a script in the scratchpad ran every check of the hooks in eight containers before each push, six minutes at a time, although [[verifying-through-ci]] already left them to CI. The user then limited Docker to what `deltahdl.yml` covers.

**How to apply:** Never answer a missing program with `brew install`, `pip install` or `uv python install` on the Mac; ask the user first when something can only run there, as the hooks do. When `python3 --version` is below 3.14, no guard is at work: edit, commit and push nothing of deltahdl, and say so. `local_build.py`, `lrm.py` and the commit hook take their tools from the image `deltahdl-tools` (`.claude/scripts/container/Dockerfile`) by themselves. What may be run at all is unchanged: [[verifying-through-ci]] still leaves clang-tidy, the assert-* checks and the hooks' linters to CI.
