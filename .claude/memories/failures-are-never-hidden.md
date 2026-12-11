---
name: failures-are-never-hidden
description: "Nothing in the repository hides a failure: deltahdl, its tests, scripts/, CI and Claude's own hooks and scripts each end a failure in a raise, a non-zero exit or a report that reaches whoever must act, after at most a bounded retry, and never swallow it, skip past it or answer it with another command that depends on the same broken thing."
metadata:
  node_type: memory
  type: feedback
  originSessionId: e10149e7-3409-4014-9cb5-13a14e355d4b
  modified: 2026-12-11T03:32:45.303Z
---

# Failures are never hidden

The rule covers every program in the repository: deltahdl under `src/`, the tests and `lib/`, the orchestrators under `scripts/` (such as `run_sv_tests` and `run_supplemental_e2e_tests`), the CI workflows, and Claude's own hooks and scripts under `.claude/`. When something goes wrong, the code ends in a raise, a non-zero exit, or a report that reaches whoever has to act on it. It never catches the error and returns a default, skips the item and carries on, or answers the failure by running something else that depends on the same broken thing.

A transient failure may be retried, but only within a bound: a fixed number of tries with exponential backoff, kept inside any timeout the caller sets. When the last try fails, the failure is reported like any other.

**Why:** The rule began with the orchestrators under `scripts/`: a run that skips what failed and ends green disguises the failure and leaves it unclear whether the run finished at all. On 2026-12-10, reviewing #5580, the user saw that autopilot's Stop hook answered a failed `gh` call, with no retry and no bound, by telling the session to run another command that needed GitHub too, so an outage became a loop of wasted turns lasting as long as the outage. They extended the rule to the whole repository.

**How to apply:**

- Recording what a person needs first is fine, such as writing the report file or printing the error with its context. The very next step is a raise, a non-zero exit, or the report itself.
- A plain `return`, `pass`, `continue`, empty `catch` or fallback value after a fatal condition is wrong. Keep quiet returns for a genuine no-op, such as a step that finds nothing to do.
- A hook reports a failure to the user, as a Stop hook's `systemMessage` does, never as an instruction to the model to carry on.
- The rule covers the failure of the program itself. Which SystemVerilog designs deltahdl reports as errors is still set by the standard ([[code-only-where-a-clause-backs-it]]).
- Complements [[ci-shows-all-output]].
