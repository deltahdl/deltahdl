---
name: verifying-through-ci
description: "deltahdl is never built on this machine: a change is traced, and CI's run of the push is its first build and its verdict, also when that run shows deltahdl broken; clang-tidy, the assert-* checks and the hooks' and scripts' own tests and linters are CI's too."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 84445ccd-f1b9-420f-afbd-5b1a412da9aa
  modified: 2027-01-02T09:30:00.000Z
---

# Verifying through CI, with nothing built here

Since 2027-01-02 deltahdl is not built on this machine at all, not even the program alone to try a design. `.claude/hooks/local_builds.py` refuses `local_build.py build`, `test` and `run`, every `cmake`, `ctest`, `ninja`, `make` and compiler, and a script that calls one. `local_build.py sync` builds nothing and stays. What the hook doesn't check:

- Trace each change and each new test through the code it reaches, and write every expected value from the standard's sentence, never from what deltahdl printed. What an older build in `build-local` does is no evidence for the code of today.
- Read the change against `etc/clang_tidy/src.yml` and `test_src.yml` and the include rules, since no compiler or linter sees it before CI does.
- Say in the commit message that nothing was built or run here. Never write that a test fails before the fix or passes after it.
- A push that breaks deltahdl is accepted. Don't hold one back for want of a build, and mend what its run lists before anything else.
- The hooks' and scripts' own tests and linters are left to CI as well: no `pytest`, mypy, pylint or other check of them here, in Docker no more than outside it ([[tools-run-in-docker]]).

**Why:** The user chose it, and accepts that a push may break deltahdl. They had ruled local builds out once before, on 2026-12-18, and allowed them again on 2026-12-25 when the cost was measured: new failures of the build or of a test had gone from 0.9 to 2.6 for every 10,000 lines added (#14251). That cost is known, so it is no reason to bring local builds back or to propose it. On 2027-01-02 they stopped a local test run and asked to finish through CI, and deltahdl was still built here twice after that, to try designs; then they ruled out every build.

**How to apply:** Only the user lifts this. When a change can't be judged by reading, push it and read its run.
