#include "elaborator/interface_variables.h"

#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/port_expression.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static bool IsOfANettype(const CompilationUnit& unit, const TypeSite& site,
                         const DataType& type) {
  return type.kind == DataTypeKind::kNamed &&
         NamedItemOf(unit, site, type, ModuleItemKind::kNettypeDecl).item !=
             nullptr;
}

TypeSite SiteOf(const ModuleDecl& decl, const TypeSite* outer) {
  return {&decl.items, decl.items.size(), SiteKind::kModule, outer};
}

std::unordered_set<std::string_view> VariablesOf(const CompilationUnit& unit,
                                                 const ModuleDecl& iface,
                                                 const TypeSite& site) {
  std::unordered_set<std::string_view> variables;
  for (const auto* ports : {&iface.ports, &iface.port_expr_objects}) {
    for (const PortDecl& port : *ports) {
      if (port.direction != Direction::kNone && !port.data_type.is_net &&
          !IsOfANettype(unit, site, port.data_type)) {
        variables.insert(port.name);
      }
    }
  }
  for (const ModuleItem* item : iface.items) {
    if (item->kind == ModuleItemKind::kVarDecl &&
        !IsOfANettype(unit, site, item->data_type)) {
      variables.insert(item->name);
    }
    if (item->kind == ModuleItemKind::kNetDecl) variables.erase(item->name);
  }
  return variables;
}

std::vector<std::string_view> ObjectsListedBy(const ModportPort& port) {
  if (port.is_named_port) return ObjectsNamedIn(port.expr);
  return {port.name};
}

}  // namespace delta
