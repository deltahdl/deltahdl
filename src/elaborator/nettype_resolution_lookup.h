#pragma once

#include <string>

#include "elaborator/type_eval.h"

namespace delta {

struct ClassDecl;
struct DataType;
struct ModuleItem;
struct SubroutineNameScope;

struct NettypeResolutionTarget {
  const ModuleItem* fn = nullptr;
  bool is_class_method = false;
  bool is_static_method = false;
  bool scope_named_nothing = false;
  const ClassDecl* cls = nullptr;
};

NettypeResolutionTarget FindNettypeResolutionFunction(
    const ModuleItem* item, const SubroutineNameScope& where,
    const TypedefMap& typedefs);

std::string NettypeScopeText(const DataType& scope);

}  // namespace delta
