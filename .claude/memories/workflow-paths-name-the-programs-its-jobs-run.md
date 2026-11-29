---
name: workflow-paths-name-the-programs-its-jobs-run
description: "A workflow's on.push.paths filter names every tree holding a program its jobs run, the Python trees included, or a change to that program never meets the job that runs it."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 71fdefb1-3397-48b8-838f-7c5e17be7223
  modified: 2026-11-08T02:13:55.121Z
---

# A workflow's paths name the programs its jobs run

`.github/workflows/deltahdl.yml` watches the Python trees its jobs run as well as the C++ ones, all of `lib/`, `scripts/` and `test/`: its jobs run the programs there, such as `run_supplemental_e2e_tests` and `run_sv_tests` in the supplemental e2e and sv-tests jobs and `assert_subclause_citations` in `assert-subclause-citations`, and the `test-<name>` jobs run their own tests.

**Why:** Without the entries, a change to one of those programs would never meet the job that runs it, nor its own tests.

**How to apply:** When a job in a workflow starts running a program from another tree, add that tree to the workflow's `paths` filter in the same commit, and add it to the tree list of the workflow's `assert-no-comments` job, which mirrors the filter.
