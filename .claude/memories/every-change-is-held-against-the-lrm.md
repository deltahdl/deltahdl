---
name: every-change-is-held-against-the-lrm
description: "Every change to deltahdl (src/, test/src/, lib/cpp/) is held against the clauses it rests on, read whole and declared with lrm.py work before the change, whether or not anything is claimed; the hooks refuse edits and commits until then. Only a purely mechanical change may be declared with lrm.py work --none, which the hooks check token by token."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-11T03:01:17.018Z
---

# Every change is held against the LRM

Adherence to IEEE 1800-2023 is a property of the change itself, not of what is said about it. Before anything under `src/`, `test/src/` or `lib/cpp/` changes, show each clause the change rests on with `python3 .claude/scripts/lrm.py show`, hold the code or test against those sentences, and declare them with `python3 .claude/scripts/lrm.py work <clause> ...`. The commit cites every declared clause and says what the change does under each.

**Why:** the citation hooks only checked claims: a clause had to be read only once something cited it. So a change to deltahdl's code or tests could be written and committed with no clause read at all. The user made clear that every change must be measured against the standard, not only the ones that make a claim.

**How to apply:**

- A fix, a new test, a refactor, a lint or red-run fix and a test rename all declare first. A refactor or lint fix names the clauses of the code it touches and keeps their behavior.
- A point no sentence settles is filed as 'needs decision' and left unchanged.
- A change that rests on no clause, and is purely mechanical, is declared with `python3 .claude/scripts/lrm.py work --none "<reason>"` instead of citing a clause it does not rest on. Its commit carries the line `No clause: <reason>`. At the commit, `.claude/hooks/mechanical.py` compares every staged file under `src/`, `test/src/` and `lib/cpp/` with HEAD token by token and refuses the commit unless each difference is: a local name renamed the same way everywhere in the function that declares it; a `U` suffix or an unsigned cast on an operand of a bitwise or shift operator; a one-character string becoming the same char; whitespace; an `#include` line; or the removal of a whole definition at namespace scope whose name occurs nowhere else in the repository. A new, deleted or non-C++ file is never mechanical. The list is closed: only the user adds to it or takes from it. The removal kind was added for a helper wrongly thought unused; asked on 2026-12-10 whether to drop it once no case needed it, the user kept it. Decided on #5531 on 2026-12-10, because the only way through before was to cite a clause the change did not rest on, a false record the [[rules-are-weighed-in-three-tiers]] memory counts against adherence.
- The hooks enforce this. `guard_edit.py` refuses an edit under `src/`, `test/src/` or `lib/cpp/`, and `guard_bash.py` refuses a shell write there, until a declaration exists whose clauses have all been shown whole since the last compaction. A commit touching those paths must cite every declared clause, and a successful commit uses the declaration up. A compaction clears it too.
- Git commands that rewrite tracked files without naming a path (`git reset --hard`, `git stash` and `git stash pop`, `git cherry-pick`, `git revert`, `git merge`, `git pull`, `git rebase`, `git switch`, `git checkout <branch>`) are not counted as writes, and `guard_bash.py` lets them through with nothing declared. They bring back content already committed or set aside, which met the gate when it was first written, and blocking them would stop routine steps such as `git pull --rebase` before a push. Decided by the user on #9324 on 2026-12-10; do not file it again.
- Tooling, CI and docs outside those paths need no declaration, because the standard says nothing about them. That includes `scripts/` (the sv-tests runner and the subclause-citation check): asked on 2026-12-06 whether to gate it as well, the user chose to keep the gate on deltahdl's own code and tests alone. On #5479 on 2026-12-11 the user narrowed the gate from `test/` and `lib/` to `test/src/` and `lib/cpp/`, matching the scope the citation checks already had. The Python tests of the tooling (`test/scripts/`, `test/lib/python/`), the Python library they share (`lib/python/`) and the build files beside them now need no declaration either. Before that, a script fix could not land: its tests had to change, a Python file can never pass the no-clause check, and citing a clause the change did not rest on is a false record.

Related: [[lrm-source-of-truth]], [[adherence-is-the-goal]], [[rules-arrive-through-hooks]].
