#pragma once

#include <vector>

#include "parser/ast_module.h"

namespace delta {

std::vector<ModuleItem*> NamesDeclaredAbovePorts(const ModuleDecl& decl);

}  // namespace delta
