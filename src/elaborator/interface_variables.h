#pragma once

#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/type_site_lookup.h"
#include "parser/ast_module.h"

namespace delta {

struct CompilationUnit;

TypeSite SiteOf(const ModuleDecl& decl, const TypeSite* outer);

std::unordered_set<std::string_view> VariablesOf(const CompilationUnit& unit,
                                                 const ModuleDecl& iface,
                                                 const TypeSite& site);

std::vector<std::string_view> ObjectsListedBy(const ModportPort& port);

}  // namespace delta
