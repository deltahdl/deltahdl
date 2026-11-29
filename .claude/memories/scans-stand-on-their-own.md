---
name: scans-stand-on-their-own
description: "A scan's result is never hidden behind another scan; no scanning job needs another or a path detector, only a scan running a script needs that script's test job, and each step that reports findings of its own carries if !cancelled()."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 71fdefb1-3397-48b8-838f-7c5e17be7223
  modified: 2026-11-29T17:20:28.560Z
---

# Scans stand on their own

Each scanning job and step in the workflows reports its own result, whatever any other scan found.

**Why:** A job or step that never ran reports neither green nor red, so a breach left standing in the first scan hides every scan behind it for as long as it stands. A scan behind a job that decides from the changed paths whether it is needed is skipped by every push that touches none of those paths, and says nothing. Running a scan on every run costs one runner and answers the question in the run graph.

**How to apply:**

- No scanning job lists another scanning job, or a job that decides from the changed paths, in its `needs:`.
- In a job that runs several scans in a row, every step that reports findings of its own carries `if: ${{ !cancelled() }}`, as the markdownlint and yamllint jobs do. The job still fails when any one of them fails, and one run names every breach.

The tests of the Python scripts are not scans: `determine-which-script-tests-to-run` decides which of them run, as [script-tests-run-only-on-untested-code](script-tests-run-only-on-untested-code.md) has it. The Python scans, `mypy-*`, `pylint-*`, the jscpd steps of `copy-paste-*` and the `assert-*` tools, run on every run.

One exception to the first rule: a scan that runs a script, such as `assert-subclause-citations`, needs that script's `test-<name>` job, either listed or above a job it lists, as [a-need-another-need-implies-is-left-out](a-need-another-need-implies-is-left-out.md) has it. The user asked that no script run before its tests have passed. A skip of the test job for unchanged code still lets the scan run, so the scan is held back only when the script's own tests fail.

Related: [ci-shows-all-output](ci-shows-all-output.md), [failing-loudly-in-orchestrators](failing-loudly-in-orchestrators.md).
