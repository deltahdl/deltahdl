---
name: verifying-through-ci
description: "Since 2026-12-18, by the user's choice, deltahdl is never built on this machine: no local_build.py build, test, run or tidy, no cmake, ninja, make, ctest or compiler, directly or from a script; changes are traced, and CI's run of the push is the first build and the verdict. Since 2026-12-23 the tests and linters of the hooks and scripts are left to CI as well."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 84445ccd-f1b9-420f-afbd-5b1a412da9aa
  modified: 2026-12-18T13:21:40.467Z
---

# Verifying through CI, with nothing built here

Since 2026-12-18 the user has ruled that deltahdl is not built on this machine at all. The Bash guard (`.claude/hooks/local_builds.py`, called from `guard_bash.py`) refuses `local_build.py build`, `test`, `run` and `tidy`, any run of `cmake`, `ctest`, `ninja`, `make` or a C or C++ compiler, and a script run through `bash`, `sh`, `zsh` or `python3` whose text does either. `local_build.py sync`, which only lays files over a worktree, stays allowed. clang-tidy was ruled out a day earlier ([[clang-tidy-runs-only-in-ci]]).

**Why:** The user chose it. Before then, local builds were used to see each new test fail on the old code and pass with the fix; that check now comes only from CI.

**How to apply:**

- Trace each change and each new test through the code it reaches, and write every expected value from the standard's sentence, never from what deltahdl printed. Say in the commit message that the test has not been run, rather than claiming it failed before the fix or passes after it.
- Read the change against `etc/clang_tidy/src.yml` and `test_src.yml`, the 1000-line limit and the include rules, since no compiler or linter checks it here.
- Every push is watched with `.claude/scripts/judge_run.py`, and the next push fixes what its verdict lists ([work-is-pushed-after-each-verdict](work-is-pushed-after-each-verdict.md)); an issue closes on CI's run ([closing-an-issue-once-its-run-is-clean](closing-an-issue-once-its-run-is-clean.md)).
- The Python hooks and scripts are left to CI too: no `pytest`, mypy or pylint run of them here. On 2026-12-23 the user asked why their tests ran on this machine while a finished push waited for them, when CI runs the same ones on every push that touches them. Read the change, commit it, push it, and mend what the verdict lists.
- Only the user lifts this rule.
