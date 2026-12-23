#pragma once

#include <string_view>
#include <unordered_map>
#include <vector>

#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_type.h"

namespace delta {

using HandleArgs =
    std::unordered_map<std::string_view, const std::vector<DataType>*>;

struct AncestryTables {
  const CompilationUnit* unit = nullptr;
  const TypedefMap* typedefs = nullptr;
};

struct ClassChain {
  std::vector<const ClassDecl*> classes;
  std::string_view undeclared_base = {};
  bool complete = true;
};

ClassChain ChainOf(const ClassDecl* cls, const std::vector<DataType>* args,
                   const AncestryTables& tables);

}  // namespace delta
