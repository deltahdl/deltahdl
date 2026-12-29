#pragma once

#include <unordered_map>
#include <unordered_set>

namespace delta {

class Arena;
struct CallEffect;
struct CompilationUnit;
struct ModuleItem;
struct SubroutineNameScope;

struct SubroutineEffects {
  bool changes_state = false;
  std::unordered_set<const ModuleItem*> calls{};
};

struct CallEffectTables {
  std::unordered_map<const ModuleItem*, SubroutineEffects> subroutines{};
  std::unordered_map<CallEffect*, std::unordered_set<const ModuleItem*>>
      sites{};
};

class StateChangingCalls {
 public:
  void NoteScope(const SubroutineNameScope& scope, Arena& arena);
  void NoteOutsideElements(const CompilationUnit& unit, Arena& arena);
  void Settle();

 private:
  void SpreadToCallers();

  CallEffectTables tables_;
};

}  // namespace delta
