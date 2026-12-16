#include "elaborator/names_above_ports.h"

#include <algorithm>
#include <cstddef>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/elaborator_scope_rules_names.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using Names = std::unordered_set<std::string_view>;

bool DeclaresANameForPorts(ModuleItemKind kind) {
  return kind == ModuleItemKind::kTypedef ||
         kind == ModuleItemKind::kNettypeDecl ||
         kind == ModuleItemKind::kParamDecl ||
         kind == ModuleItemKind::kImportDecl;
}

void AddRead(const Expr* e, Names& names) {
  std::vector<const Expr*> reads;
  CollectBareIdents(e, reads);
  for (const Expr* read : reads) names.insert(read->text);
}

template <typename Declared>
void AddDeclaredRead(const Declared& type, Names& names) {
  names.insert(type.type_name);
  names.insert(type.scope_name);
  AddRead(type.packed_dim_left, names);
  AddRead(type.packed_dim_right, names);
  for (const auto& range : type.extra_packed_dims) {
    AddRead(range.first, names);
    AddRead(range.second, names);
  }
}

void AddTypeRead(const DataType& type, Names& names) {
  AddDeclaredRead(type, names);
  AddRead(type.type_ref_expr, names);
  for (const EnumMember& member : type.enum_members) {
    AddRead(member.value, names);
  }
  for (const StructMember& member : type.struct_members) {
    AddDeclaredRead(member, names);
    for (const Expr* dim : member.unpacked_dims) AddRead(dim, names);
    if (member.nested_type != nullptr) AddTypeRead(*member.nested_type, names);
  }
}

bool ReadsAnyOf(const ModuleItem& item, const Names& left_behind) {
  Names reads;
  AddTypeRead(item.data_type, reads);
  AddTypeRead(item.typedef_type, reads);
  AddRead(item.init_expr, reads);
  for (const Expr* dim : item.unpacked_dims) AddRead(dim, reads);
  return std::any_of(reads.begin(), reads.end(), [&](std::string_view name) {
    return left_behind.contains(name);
  });
}

}  // namespace

std::vector<ModuleItem*> NamesDeclaredAbovePorts(const ModuleDecl& decl) {
  std::vector<ModuleItem*> found;
  Names left_behind;
  for (std::size_t i = 0; i < decl.items_above_ports; ++i) {
    ModuleItem* item = decl.items[i];
    if (DeclaresANameForPorts(item->kind) && !ReadsAnyOf(*item, left_behind)) {
      found.push_back(item);
    } else if (!item->name.empty()) {
      left_behind.insert(item->name);
    }
  }
  return found;
}

}  // namespace delta
