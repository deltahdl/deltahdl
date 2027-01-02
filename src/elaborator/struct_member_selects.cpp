#include "elaborator/struct_member_selects.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static FoundItem NamedTypeAt(const CompilationUnit& unit,
                             const SitedType& named) {
  const FoundItem kTypedef = TypedefOf(unit, named.site, *named.type);
  return kTypedef.item != nullptr ? kTypedef
                                  : NamedItemOf(unit, named.site, *named.type,
                                                ModuleItemKind::kNettypeDecl);
}

SitedType ThroughTypedefsAt(const CompilationUnit& unit, SitedType named) {
  for (FoundItem def = NamedTypeAt(unit, named); def.item != nullptr;
       def = NamedTypeAt(unit, named)) {
    named = {&def.item->typedef_type, def.site,
             named.dims + def.item->unpacked_dims.size()};
  }
  return named;
}

namespace {

struct ReachedType {
  SitedType sited;
  std::string_view type_name;
};

bool IsAggregate(const ReachedType& reached) {
  const DataType* type = reached.sited.type;
  return type != nullptr && reached.sited.dims == 0 &&
         (type->kind == DataTypeKind::kStruct ||
          type->kind == DataTypeKind::kUnion);
}

const StructMember* MemberOf(const ReachedType& holder, std::string_view name) {
  if (!IsAggregate(holder)) return nullptr;
  const std::vector<StructMember>& members = holder.sited.type->struct_members;
  const auto kFound = std::ranges::find(members, name, &StructMember::name);
  return kFound == members.end() ? nullptr : &*kFound;
}

SitedType MemberType(const CompilationUnit& unit, const TypeSite& site,
                     const StructMember& member) {
  const std::size_t kDims = member.unpacked_dims.size();
  if (member.nested_type != nullptr) return {member.nested_type, site, kDims};
  DataType written;
  written.type_name = member.type_name;
  written.scope_name = member.scope_name;
  written.outer_scope_names = member.outer_scope_names;
  const FoundItem kDef = TypedefOf(unit, site, written);
  if (kDef.item == nullptr) return {};
  return ThroughTypedefsAt(unit, {&kDef.item->typedef_type, kDef.site,
                                  kDims + kDef.item->unpacked_dims.size()});
}

ReachedType NamedReached(const SitedType& written,
                         const CompilationUnit& unit) {
  if (written.type == nullptr) return {};
  const std::string_view kTypeName = written.type->kind == DataTypeKind::kNamed
                                         ? written.type->type_name
                                         : std::string_view();
  return {ThroughTypedefsAt(unit, written), kTypeName};
}

ReachedType Reached(const Expr& e, const CompilationUnit& unit,
                    const RootTypeOf& root_type) {
  if (e.kind == ExprKind::kIdentifier) {
    return NamedReached(root_type(e), unit);
  }
  if (e.kind == ExprKind::kSelect) {
    ReachedType element = Reached(*e.base, unit, root_type);
    if (element.sited.dims == 0) return {};
    if (e.index_end == nullptr) --element.sited.dims;
    return element;
  }
  if (e.kind != ExprKind::kMemberAccess) return {};
  if (e.is_scope_resolution) return NamedReached(root_type(e), unit);
  const ReachedType kHolder = Reached(*e.lhs, unit, root_type);
  const StructMember* member = MemberOf(kHolder, e.rhs->text);
  if (member == nullptr) return NamedReached(root_type(e), unit);
  return {MemberType(unit, kHolder.sited.site, *member), member->type_name};
}

}  // namespace

static std::string_view LastNameOf(const Expr& holder) {
  const Expr* at = &holder;
  while (at->kind == ExprKind::kSelect) at = at->base;
  return at->kind == ExprKind::kMemberAccess ? at->rhs->text : at->text;
}

void ReportNoMember(const Expr& access, const DataType& aggregate,
                    std::string_view type_name, DiagEngine& diag) {
  const char* noun =
      aggregate.kind == DataTypeKind::kUnion ? "union" : "structure";
  const std::string kAggregate =
      type_name.empty()
          ? std::format("the {} of '{}'", noun, LastNameOf(*access.lhs))
          : std::format("{} '{}'", noun, FirstNameOf(type_name));
  diag.ErrorOnce(
      access.rhs->range.start,
      std::format("{} has no member named '{}'", kAggregate, access.rhs->text),
      Subclause("23.7"));
}

void ReportMemberOfPackedArray(const Expr& access, DiagEngine& diag) {
  diag.ErrorOnce(
      access.rhs->range.start,
      std::format("the packed array '{}' has no member named '{}'; select one "
                  "of its elements first",
                  LastNameOf(*access.lhs), access.rhs->text),
      Subclause("23.7"));
}

void ReportUndeclaredAggregateMember(const Expr& access,
                                     const CompilationUnit& unit,
                                     const RootTypeOf& root_type,
                                     DiagEngine& diag) {
  if (access.rhs->text == "rand_mode") return;
  const ReachedType kHolder = Reached(*access.lhs, unit, root_type);
  if (!IsAggregate(kHolder) || MemberOf(kHolder, access.rhs->text) != nullptr) {
    return;
  }
  ReportNoMember(access, *kHolder.sited.type, kHolder.type_name, diag);
}

}  // namespace delta
