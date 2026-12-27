#pragma once

#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/type_ref_walks.h"

namespace delta {

struct ModuleItem;

struct ConstFuncNames {
  std::vector<ProceduralLocal> values;
  std::vector<const ModuleItem*> types;
};

ConstFuncNames NamesVisibleAt(const ConstFuncSeverityCall& call, Arena& arena);

}  // namespace delta
