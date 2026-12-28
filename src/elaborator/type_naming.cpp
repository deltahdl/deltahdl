#include "elaborator/type_naming.h"

#include <cstddef>
#include <string_view>
#include <vector>

#include "elaborator/second_type_names.h"
#include "elaborator/type_name_paths.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/type_names_in_expr.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/member_type.h"

namespace delta {

namespace {

bool HasNoScope(const DataType& type) {
  return type.scope_name.empty() || type.scope_name == "$unit";
}

void TakeWritten(const DataType& written, DataType& type) {
  if (&written == &type) return;
  const std::string_view kGivenTo = type.param_arg_name;
  type = written;
  type.param_arg_name = kGivenTo;
}

}  // namespace

void TypeNaming::Visit(const TypeDefinition* definition) {
  if (definition == nullptr || IsInterfaceBased(*definition) ||
      !visited_.insert(definition).second)
    return;
  if (definition->item != nullptr) {
    for (Expr* dim : definition->item->unpacked_dims) NameIn(dim, *definition);
  }
  NameIn(*definition->type, *definition);
}

void TypeNaming::NameIn(DataType& type, const TypeDefinition& writer) {
  NameType(type, writer);
  for (Expr* part :
       {type.type_ref_expr, type.packed_dim_left, type.packed_dim_right,
        type.enum_base_name_dim_left, type.enum_base_name_dim_right})
    NameIn(part, writer);
  for (const auto& [kLeft, kRight] : type.extra_packed_dims) {
    NameIn(kLeft, writer);
    NameIn(kRight, writer);
  }
  for (const EnumMember& constant : type.enum_members)
    NameIn(constant.value, writer);
  for (StructMember& member : type.struct_members) NameIn(member, writer);
  for (DataType& given : type.type_params) NameIn(given, writer);
  for (DataType& scope : type.specialized_scopes) {
    for (DataType& given : scope.type_params) NameIn(given, writer);
  }
}

void TypeNaming::NameIn(StructMember& member, const TypeDefinition& writer) {
  for (Expr* dim : member.unpacked_dims) NameIn(dim, writer);
  NameIn(member.init_expr, writer);
  DataType type = TypeOfMember(member);
  const std::size_t kBefore = written_;
  NameIn(type, writer);
  if (written_ != kBefore) GiveMemberType(member, type, tools_.arena);
}

void TypeNaming::NameIn(Expr* e, const TypeDefinition& writer) {
  VisitTypeNamesIn(
      e, {.name = [&](Expr& name, bool) { NameInExpr(name, writer, false); },
          .argument = [&](Expr* given) { NameIn(given, writer); },
          .type = [&](DataType& type) { NameIn(type, writer); }});
}

void TypeNaming::NameArgument(Expr* given, const TypeDefinition& writer) {
  if (given->kind == ExprKind::kIdentifier) NameInExpr(*given, writer, true);
  NameIn(given, writer);
}

void TypeNaming::NameType(DataType& type, const TypeDefinition& writer) {
  if (type.kind == DataTypeKind::kEnum && !type.enum_base_name.empty()) {
    NameEnumBase(type, writer);
    return;
  }
  const DataType& written = *tools_.walk.Written(type);
  const NamedType kNamed = Named(written, writer);
  if (written.scope_name.empty() &&
      TakesAnotherName(written.type_name, kNamed)) {
    const std::vector<std::string_view> kPath = PathOf(kNamed);
    TakeWritten(written, type);
    if (IsReachedBy(kPath)) {
      PutBeforeName(kPath, type);
    } else {
      type.type_name = tools_.second_names.Of(kNamed, type.type_name);
    }
    ++written_;
  }
  Visit(kNamed.definition);
}

void TypeNaming::NameEnumBase(DataType& type, const TypeDefinition& writer) {
  DataType base;
  base.kind = DataTypeKind::kNamed;
  base.type_name = type.enum_base_name;
  const NamedType kNamed = Named(base, writer);
  if (TakesAnotherName(base.type_name, kNamed)) {
    type.enum_base_name = tools_.second_names.Of(kNamed, base.type_name);
    ++written_;
  }
  Visit(kNamed.definition);
}

void TypeNaming::NameInExpr(Expr& name, const TypeDefinition& writer,
                            bool takes_class) {
  const DataType kSpelled = TypeNamedByExpr(name);
  if (kSpelled.kind != DataTypeKind::kNamed) return;
  const NamedType kNamed = Named(kSpelled, writer);
  if ((takes_class || !kNamed.is_class) && HasNoScope(kSpelled) &&
      TakesAnotherName(kSpelled.type_name, kNamed))
    Rename(name, kSpelled.type_name, kNamed);
  Visit(kNamed.definition);
}

void TypeNaming::Rename(Expr& name, std::string_view spelled,
                        const NamedType& named) const {
  name.text = tools_.second_names.Of(named, spelled);
  name.scope_prefix = {};
  if (name.kind == ExprKind::kIdentifier) name.written_name = spelled;
}

std::vector<std::string_view> TypeNaming::PathOf(const NamedType& named) const {
  return PathTo(named, tools_.names);
}

NamedType TypeNaming::Named(const DataType& type,
                            const TypeDefinition& writer) const {
  const NamedType* stands_for = tools_.second_names.StandsFor(type.type_name);
  if (stands_for != nullptr) return *stands_for;
  NamedType named = tools_.walk.NamedIn(type, writer);
  if (named.definition != nullptr && named.seen_in == named.scope) {
    named.scope = named.definition->scope;
    named.seen_in = named.scope;
  }
  return named;
}

bool TypeNaming::TakesAnotherName(std::string_view name,
                                  const NamedType& named) const {
  return named.scope != nullptr && !named.is_object &&
         tools_.second_names.StandsFor(name) == nullptr &&
         IsMistaken(name, named);
}

}  // namespace delta
