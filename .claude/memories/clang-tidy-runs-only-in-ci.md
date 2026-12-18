---
name: clang-tidy-runs-only-in-ci
description: "clang-tidy is never built or run on this machine: no local_build.py tidy, no clang-tidy or run-clang-tidy, no container or package that installs it; CI's lint jobs alone run it, and guard_bash.py refuses a local run"
metadata:
  node_type: memory
  type: feedback
  modified: 2026-12-18T04:36:34.015Z
  originSessionId: 585d24e3-5a26-4033-a2c3-64cfb421c0a0
---

# clang-tidy runs only in CI

Since 2026-12-17, by the user's choice, clang-tidy is neither built nor run on this machine. That rules out `local_build.py tidy` (which builds a Docker image holding CI's clang-tidy and runs it together with clang-include-cleaner), calling `clang-tidy`, `run-clang-tidy` or any wrapper of them, and building, installing or containerising clang-tidy through apt, Homebrew, pip, Docker, CMake, make or Ninja. `.claude/hooks/guard_bash.py` refuses each of these with the reason, and the commit and push rules in `.claude/hooks/rules.py` no longer ask for a local lint.

The `lint-src-with-clang-tidy` and `lint-tests-with-clang-tidy` jobs in CI are what lint a change. Before a push, the change is read against `etc/clang_tidy/src.yml` and `test_src.yml` by eye: the size limits, the naming rules and the checks that failed recently. A finding CI reports is fixed in the next push like any other red failure ([[work-is-pushed-after-each-verdict]]).

The local clang-include-cleaner check went with `local_build.py tidy`, since the two ran together; CI's `clang-include-cleaner-headers` job still runs it.

**Why:** The user set the rule on 2026-12-17 without giving a reason, the same day CI's lint jobs were split into shards (16 for src, 17 for the tests), and those jobs lint every change pushed.

**How to apply:** Never start a local clang-tidy run in any form, even to check a single fix; since 2026-12-18 nothing else is built here either ([[verifying-through-ci]]), so read each change against the lint configs and leave linting to CI. Only the user lifts this.
