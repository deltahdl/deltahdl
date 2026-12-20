---
name: every-change-is-held-against-the-lrm
description: "Every change to deltahdl (src/, test/src/, lib/cpp/) is held against the clauses it rests on, read whole and declared with lrm.py work before the change, whether or not anything is claimed; the hooks refuse edits and commits until then. Only a purely mechanical change may be declared with lrm.py work --none, which the hooks check token by token."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 060165e7-f747-4824-8da3-e8782842efbd
  modified: 2026-12-20T12:00:00.000Z
---

# Every change is held against the LRM

Adherence to IEEE 1800-2023 is a property of the change itself, not of what is said about it. Before anything under `src/`, `test/src/` or `lib/cpp/` changes, show each clause the change rests on with `python3 .claude/scripts/lrm.py show`, hold the code or test against those sentences, and declare them with `python3 .claude/scripts/lrm.py work <clause> ...`. The commit cites every declared clause and says what the change does under each.

**Why:** The citation checks hold only claims: a clause has to be read only once something cites it. Without this rule a change to deltahdl's code or tests could be written and committed with no clause read at all, and every change, not only one that makes a claim, is measured against the standard.

**How to apply:**

- A fix, a new test, a refactor, a lint or red-run fix and a test rename all declare first. A refactor or lint fix names the clauses of the code it touches and keeps their behavior.
- A point the standard leaves open, once every clause `lrm.py related` lists for it has been read, is filed as 'needs decision' and left unchanged ([[a-question-the-rules-answer-is-not-a-decision]]).
- A change that rests on no clause, and is purely mechanical, is declared with `python3 .claude/scripts/lrm.py work --none "<reason>"` instead of citing a clause it does not rest on. Its commit carries the line `No clause: <reason>`. At the commit, `.claude/hooks/mechanical.py` compares every staged file under `src/`, `test/src/` and `lib/cpp/` with HEAD token by token and refuses the commit unless each difference is: a local name renamed the same way everywhere in the function that declares it; a `U` suffix or an unsigned cast on an operand of a bitwise or shift operator; a one-character string becoming the same char; whitespace; an `#include` line; the removal of a whole definition at namespace scope whose name occurs nowhere else in the repository; the removal of a whole gtest case, which defines nothing another file can name; the deletion of a whole `.cpp` or `.h` file when no C++ or build file the commit keeps names it and no C++ file it keeps uses a name the file defines with external linkage; or the removal of `CMakeLists.txt` lines that name only files the same commit deletes. The user added the last three in #13008 so that dead code outside the standard, such as the synthesizer's technology mapping, can be deleted under `--none`. A new file, or a deleted or changed non-C++ file other than those build lines, is never mechanical. The list is closed: only the user adds to it or takes from it. The no-clause declaration exists because the only other way through is to cite a clause the change does not rest on, a false record the [[rules-are-weighed-in-three-tiers]] memory counts against adherence (#5531).
- The hooks enforce this. `guard_edit.py` refuses an edit under `src/`, `test/src/` or `lib/cpp/`, and `guard_bash.py` refuses a shell write there, until a declaration exists whose clauses have all been shown whole since the last compaction. A commit touching those paths must cite every declared clause, and a successful commit uses the declaration up. A compaction clears it too.
- Git commands that rewrite tracked files without naming a path (`git reset --hard`, `git stash` and `git stash pop`, `git cherry-pick`, `git revert`, `git merge`, `git pull`, `git rebase`, `git switch`, `git checkout <branch>`) are not counted as writes, and `guard_bash.py` lets them through with nothing declared. They bring back content already committed or set aside, which met the gate when it was first written, and blocking them would stop routine steps such as `git pull --rebase` before a push. #9324 records this; do not file it again.
- Tooling, CI and docs outside those paths need no declaration, because the standard says nothing about them. The gate holds deltahdl's own code and tests alone, `src/`, `test/src/` and `lib/cpp/` (#5479), the same scope as the citation checks. So `scripts/` (the sv-tests runner and the subclause-citation check), the Python tests of the tooling (`test/scripts/`, `test/lib/python/`), the Python library they share (`lib/python/`) and the build files beside them need no declaration: a Python file can never pass the no-clause check, and citing a clause a script fix does not rest on is a false record.

Related: [[lrm-source-of-truth]], [[adherence-is-the-goal]], [[rules-arrive-through-hooks]].
