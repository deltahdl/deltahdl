---
name: job-names-start-with-a-verb
description: "The first word of a new CI job's name is a verb, as in summarize-commits; a composite action's name follows the same form; a renamed older job keeps the form of its family."
metadata:
  node_type: memory
  type: feedback
  originSessionId: be53c13f-03bb-4ddf-b834-c4e0b8cde655
  modified: 2026-11-29T06:24:13.605Z
---

# Job names start with a verb

The first word of a new job's name under `.github/workflows/` is a verb saying what the job does, as in `summarize-commits` or `assert-no-comments`. A composite action under `.github/actions/` is named the same way, as in `install-llvm`.

**Why:** The user asked for it. A verb first tells a reader of the run page what the job does, not only what it is about. This follows from [names-say-what-a-thing-does](names-say-what-a-thing-does.md).

**How to apply:** Name each job and action a change adds with a verb first. The verb is the action the job takes, judged by what its steps do rather than by what it is near: the job that looks up recorded passes and outputs which `test-<name>` jobs run is `determine-which-script-tests-to-run`, since it decides something and finds nothing. Older jobs named otherwise, such as `clang-format` or `yamllint`, are left as they are unless the user asks. A rename of an older job keeps the form of the family it belongs to rather than taking a verb: the jobs running the repository's own end-to-end suite became `supplemental-e2e-test-<variant>`, matching `unit-test-<variant>` and `integration-test-<variant>`, because the user chose that over `run-supplemental-e2e-tests-<variant>`.
