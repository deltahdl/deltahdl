#include "elaborator/handle_paths.h"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/type_site_lookup.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "parser/member_type.h"

namespace delta {

namespace {

SitedType TypeOfObject(const ObjectPath& written) {
  const RtlirModule& holder = written.holder;
  const TypeSite kSite{&holder.decl->items, holder.decl->items.size()};
  const auto kVariable =
      std::ranges::find(holder.variables, written.object, &RtlirVariable::name);
  if (kVariable != holder.variables.end())
    return {kVariable->written_type, kSite};
  const auto kPort =
      std::ranges::find(holder.ports, written.object, &RtlirPort::name);
  return {kPort == holder.ports.end() ? nullptr : kPort->declared_type, kSite};
}

const ClassDecl* ClassOfBlock(const ObjectPath& written,
                              std::string_view name) {
  for (const RtlirGenBlockClass& held : written.holder.gen_block_classes) {
    if (held.decl->name == name &&
        written.object.starts_with(InnermostScope(held.gen_block_prefixes)))
      return held.decl;
  }
  return nullptr;
}

}  // namespace

SitedType HandlePaths::MemberAt(const SitedType& aggregate,
                                std::string_view name) {
  const std::vector<StructMember>& members = aggregate.type->struct_members;
  const auto kMember = std::ranges::find(members, name, &StructMember::name);
  if (kMember == members.end()) return {};
  return {&member_types_.emplace_back(TypeOfMember(*kMember)), aggregate.site};
}

const ClassDecl* HandlePaths::ClassAt(const SitedType& handle,
                                      const ObjectPath& written) const {
  const DataType& type = *handle.type;
  if (type.kind != DataTypeKind::kNamed) return nullptr;
  if (!type.scope_name.empty())
    return ScopedClass(unit_, handle.site, type.scope_name, type.type_name);
  const ClassDecl* in_block = ClassOfBlock(written, type.type_name);
  return in_block != nullptr ? in_block
                             : ClassIn(unit_, handle.site, type.type_name);
}

std::optional<HeldObject> HandlePaths::Follow(const ObjectPath& written) {
  std::optional<HeldObject> held;
  SitedType at = TypeOfObject(written);
  for (std::size_t i = written.steps; i < written.path.size(); ++i) {
    if (at.type == nullptr) return held;
    const std::string_view kName = written.path[i].name;
    at = ThroughTypedefsAt(unit_, at);
    if (at.type->kind == DataTypeKind::kVirtualInterface)
      return HeldObject{.handle_steps = i};
    if (at.type->kind == DataTypeKind::kStruct ||
        at.type->kind == DataTypeKind::kUnion) {
      at = MemberAt(at, kName);
      continue;
    }
    const ClassDecl* cls = ClassAt(at, written);
    if (cls == nullptr) return held;
    held =
        HeldObject{.handle_steps = i, .handle = {cls, &at.type->type_params}};
    const OwnedMember kProperty = FindMemberAndOwner(cls, kName, &unit_);
    if (kProperty.member == nullptr) return held;
    if (kProperty.member->is_static) held->shared = kProperty.member;
    at = {&kProperty.member->data_type, DeclaringSite(*kProperty.owner, unit_)};
  }
  return held;
}

bool ReachesBehindHandle(const CompilationUnit& unit, const RtlirModule& mod,
                         const GenBlockPrefixes& blocks, const Expr& target) {
  const std::vector<PathStep> kPath = PathOfTarget(target, {});
  if (kPath.size() < 2) return false;
  const std::string_view kRoot = kPath.front().name;
  const RtlirVariable* variable =
      NearestDeclarationOf(kRoot, mod, blocks).variable;
  return HandlePaths(unit)
      .Follow({.holder = mod,
               .object = variable == nullptr ? kRoot : variable->name,
               .path = kPath,
               .steps = 1})
      .has_value();
}

}  // namespace delta
