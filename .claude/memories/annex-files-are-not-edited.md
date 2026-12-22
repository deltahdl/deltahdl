---
name: annex-files-are-not-edited
description: "The six annex headers in src/simulator/ (vpi_user.h, sv_vpi_user.h, vpi_compatibility.h, svdpi.h, svdpi_src.h, svdpi_sv31a.h) are their annexes' text and are never edited: a platform shim goes in the build, and a check the text trips is changed to leave them out."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 71fdefb1-3397-48b8-838f-7c5e17be7223
  modified: 2026-12-22T23:44:04.000Z
---

# Annex files are not edited

`src/simulator/vpi_user.h` is the file Annex K.2 prints and holds nothing of the repository's own; a platform problem in it is solved outside the file.

**Why:** The text is the standard's, and a departure in it, however small, is a departure from the source of truth ([lrm-source-of-truth](lrm-source-of-truth.md)).

**How to apply:** Leave the annex's text byte for byte. When a platform needs something ahead of the file, give it from the build (`CMakeLists.txt` passes `-include stdint.h` on APPLE, where the annex's `<sys/types.h>` fallback leaves `uint64_t` undeclared) or from the translation unit that reads the file, never from inside it. The same holds for the other five annex headers in `src/simulator/`: `sv_vpi_user.h`, `vpi_compatibility.h`, `svdpi.h`, `svdpi_src.h` and `svdpi_sv31a.h`. The `assert-lrm-mandated-files` job in `.github/workflows/deltahdl.yml` pins each one by its SHA-256 and fails when the content departs from the pin. A change to one of them is a re-verification against the annex's printed pages and a new pin in the same commit, and nothing else. A check that the annex's text trips is excluded from the file, never fixed inside it: `ExcludeHeaderFilterRegex` in both clang-tidy configurations leaves out all six, `assert-no-comments` and the src scan and report of `assert-cpp-definition-is-used` pass `--exclude` with all six (the dead-code job reported type aliases and structure members the annexes print and deltahdl never names, #5390), and the file-line cap leaves out `vpi_user.h` by name, so the annex's text is never split. Such a finding needs nobody's decision: the pin already keeps the six to the annexes' text, so leaving them out of a check hides none of deltahdl's own code, and a check the files trip is changed to leave them out at once. Their comments are the standard's text and stay. `vpi_user.h`'s include of `vpi_compatibility.h` stands as Annex K.2 prints it, with no pragma, and Annex L.1 has an application reach the compatibility macros through `vpi_user.h` alone, never by including `vpi_compatibility.h` itself.
