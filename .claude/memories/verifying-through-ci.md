---
name: verifying-through-ci
description: "A change's own test targets are built and run on this machine before its commit, through local_build.py, as many as the change needs; the rest of the suite, clang-tidy, the assert-cpp-* and assert-*-tests-are-*-tests checks and the verdict are CI's, and so are the tests and linters of the hooks and scripts, which no hook refuses."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 84445ccd-f1b9-420f-afbd-5b1a412da9aa
  modified: 2026-12-27T13:12:54.503Z
---

# Verifying a change: its own tests here, the verdict from CI

Before a change to deltahdl is committed, the test targets it touches are built and run on this machine. `.claude/scripts/local_build.py` takes any number of single targets and refuses a name for the whole suite, and the hooks refuse every other build and every run of clang-tidy, of an assert-cpp-* program and of `assert_tests_are_in_their_tier`, which CI's assert-*-tests-are-*-tests jobs run. What they don't check:

- `local_build.py sync --file <path>=<path> …` puts a clean checkout at HEAD and lays the named files over it. Lay the new test alone first, with its tier's `CMakeLists.txt` when the file is new, and see it fail. Then lay the fix as well and see it pass. The working tree itself is never built, so sync again after every edit.
- `local_build.py test <target> …` runs the targets it names, in the background. With more than one, each target's output is in `build-local/logs`.
- Trace each change through the code it reaches all the same, and write every expected value from the standard's sentence, never from what deltahdl printed.
- Say in the commit message which tests were run here. One that was not is said not to have been run, never to pass.
- CI builds and tests everything and gives the verdict. What a change touches is run here, nearest targets first, and the others are left to CI.
- The hooks' and scripts' own tests and linters are left to CI too: no `pytest`, mypy, pylint or other check of them here, in Docker no more than outside it ([[tools-run-in-docker]]). Read the change, commit it, push it, and mend what the verdict lists.

**Why:** The user ruled out local builds on 2026-12-18 and allowed them again on 2026-12-25, once the cost of doing without was measured: new failures of the build or of a test had gone from 0.9 to 2.6 for every 10,000 lines added (#14251). A limit of 60 targets a call and one call a command came with that permission; on 2026-12-27 they removed both, so a change is tested here as widely as it calls for. The same day they ruled out linting through `local_build.py`, whose step for it is gone, and those two families of checks, because each keeps this machine busy for very long. On 2026-12-23 they asked why the hooks' tests ran on this machine while a finished push waited for them, when CI runs the same ones on every push that touches them.

**How to apply:** Put no number on the targets, in a call or in a command, and bring neither limit back. Give `local_build.py` no step that lints or checks. Only the user lifts the rest.
