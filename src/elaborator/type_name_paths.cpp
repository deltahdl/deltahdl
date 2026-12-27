#include "elaborator/type_name_paths.h"

#include <string_view>
#include <vector>

#include "common/arena.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"
#include "parser/member_type.h"

namespace delta {

std::vector<std::string_view> PathTo(const NamedType& named,
                                     const ScopeNames& names) {
  const bool kIsParameter = !named.is_class && (named.definition == nullptr ||
                                                named.definition->is_parameter);
  if (kIsParameter) return {};
  std::vector<std::string_view> path;
  const NameScope* at = named.scope;
  for (; at->cls != nullptr; at = at->outer) {
    if (!at->cls->params.empty()) return {};
    path.insert(path.begin(), at->cls->name);
  }
  const auto kName = names.find(at);
  if (kName == names.end()) return {};
  path.insert(path.begin(), kName->second);
  return path;
}

void PutBeforeName(const std::vector<std::string_view>& path, DataType& type) {
  type.scope_name = path.back();
  type.outer_scope_names.assign(path.begin(), path.end() - 1);
}

void GiveMemberType(StructMember& member, const DataType& type, Arena& arena) {
  ApplyMemberType(member, type);
  const bool kWhole =
      type.kind == DataTypeKind::kStruct || type.kind == DataTypeKind::kUnion ||
      type.kind == DataTypeKind::kEnum || type.type_ref_expr != nullptr;
  member.nested_type = kWhole ? arena.Create<DataType>(type) : nullptr;
}

}  // namespace delta
