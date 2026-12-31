---
name: finish-what-is-started
description: "Finishing the issues and tasks already begun is what matters, never where a task came from; a problem met on the way, a lint error excepted, is filed as an issue at once and waits its turn, one about a hook is filed only when real work ran into it and then goes first, and what is started is taken nearest to done first."
metadata:
  type: feedback
---

# Finish what is started

What is begun is brought to an end before anything else is begun. An issue is started while it carries the label `already started` and not `needs decision`, by the user's choice of 2026-12-31; commits that name it count for nothing here. `.claude/hooks/started_label.py` puts the label on once files are changed for the issue and takes it off when the issue is closed. `.claude/hooks/priorities.py` refuses work on deltahdl for any other issue while a started one is open. A fix that waits for CI finishes nothing: nobody knows yet whether it solves its issue. This note holds what the hook can't:

- Among the started ones, take first those nearest to done: one a passing run already shows solved is closed, then one short of a test or a few gaps, then the rest.
- A problem met on the way is filed as an issue the moment it is found, and so is a trace or lead put down unfinished, with what it found and what is still to find out. Its fix waits. Neither a task nor a commit is made for it to get it past the hook. A lint error is the exception, by the user's choice of 2026-12-27: it gets no issue and is fixed as the failing job it is.
- An issue labelled `hooks` doesn't wait for what is started, by the user's choice of 2026-12-27: `priorities.py` puts it before all new work on deltahdl, a failing run's fix included, and only a change of deltahdl not pushed yet is finished before it. Its task goes to the front of the list as soon as it is filed.
- Because it goes first, a problem of a hook is filed only when it is worth fixing, by the user's choice of 2026-12-27: it got in the way or missed something during real work and is likely to matter again, or the user asked for it. Gaps in the hooks are not looked for, and any other problem of one is told to the user in a sentence. Of the 72 `hooks` issues, 46 were filed in three days, the last of them for ways of writing a command that were found by looking for them, while deltahdl waited.
- It is linked as blocking a started issue only when that one truly cannot be finished without it ([[a-blocking-issue-is-linked-on-github]]). The work then turns to the blocking issue, by the user's choice of 2026-12-28, and is not done alongside: put the unfinished work aside with `git stash`, its designs in the scratchpad renamed from `.sv` to `.txt` so that they hold no push, write in `push_state.md` what was put aside, give the blocking issue a task in front and a push of its own, and come back once it is closed.
- What the user requests directly is done at once, unless they place it elsewhere.

**Why:** On 2026-12-24 the user saw issues and tasks pile up while few were closed. Findings had been fixed ahead of everything else, by an earlier rule, so each fix opened more work: from 2026-12-18 to 2026-12-24, 916 issues were opened and 392 closed, and 186 of the open ones already had commits. The user named the cause: new work begun while CI had yet to show whether the last fix closed its issue. They do not mind which list work came from, only that it is finished and not left for something else.

**How to apply:** Before taking anything up, run `python3 .claude/hooks/started_issues.py` and pick from what it lists. Tell the user how many it lists when reporting progress.
