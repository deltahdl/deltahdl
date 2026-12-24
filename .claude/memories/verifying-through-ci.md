---
name: verifying-through-ci
description: "Every change is traced and CI's run of the push is its first build and its verdict; the hooks refuse local builds of deltahdl, and the tests and linters of the hooks and scripts are left to CI too, which no hook refuses."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 84445ccd-f1b9-420f-afbd-5b1a412da9aa
  modified: 2026-12-24T03:20:53.000Z
---

# Verifying through CI, with nothing built here

The hooks refuse every build of deltahdl and every run of clang-tidy on this machine. They don't check the rest of the rule:

- Trace each change and each new test through the code it reaches, and write every expected value from the standard's sentence, never from what deltahdl printed.
- Say in the commit message that a test has not been run, rather than claiming it failed before the fix or passes after it.
- The hooks' and scripts' own tests and linters are left to CI too: no `pytest`, mypy or pylint run of them here. Read the change, commit it, push it, and mend what the verdict lists.

**Why:** The user ruled out local builds on 2026-12-18. On 2026-12-23 they asked why the hooks' tests ran on this machine while a finished push waited for them, when CI runs the same ones on every push that touches them.

**How to apply:** Only the user lifts this rule.
