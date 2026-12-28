#include "elaborator/hidden_type_names.h"

#include <cstddef>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "elaborator/second_type_names.h"
#include "elaborator/type_name_paths.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/type_names_in_expr.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/member_type.h"

namespace delta {

namespace {

bool HasNoScope(const DataType& type) {
  return type.scope_name.empty() ||
         (type.scope_name == "$unit" && type.outer_scope_names.empty());
}

void TakeWritten(const DataType& written, DataType& type) {
  if (&written == &type) return;
  const std::string_view kGivenTo = type.param_arg_name;
  type = written;
  type.param_arg_name = kGivenTo;
}

class HiddenTypeNames {
 public:
  HiddenTypeNames(const TypeDefinitions& definitions, TypeNameWalk& walk,
                  const ScopeNames& names, SecondTypeNames& second_names,
                  Arena& arena)
      : definitions_(definitions),
        walk_(walk),
        names_(names),
        second_names_(second_names),
        arena_(arena) {}

  void Name() {
    for (const TypeDefinition& definition : definitions_.All()) {
      reader_ = &definition;
      visited_.clear();
      Visit(&definition);
    }
  }

 private:
  void Visit(const TypeDefinition* definition) {
    if (definition == nullptr || IsInterfaceBased(*definition) ||
        !visited_.insert(definition).second)
      return;
    if (definition->item != nullptr) {
      for (Expr* dim : definition->item->unpacked_dims)
        NameIn(dim, *definition);
    }
    NameIn(*definition->type, *definition);
  }

  void NameIn(DataType& type, const TypeDefinition& writer) {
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

  void NameIn(StructMember& member, const TypeDefinition& writer) {
    for (Expr* dim : member.unpacked_dims) NameIn(dim, writer);
    NameIn(member.init_expr, writer);
    DataType type = TypeOfMember(member);
    const std::size_t kBefore = written_;
    NameIn(type, writer);
    if (written_ != kBefore) GiveMemberType(member, type, arena_);
  }

  void NameIn(Expr* e, const TypeDefinition& writer) {
    VisitTypeNamesIn(e,
                     {.name =
                          [&](Expr& name) {
                            NameInExpr(name, writer);
                            return false;
                          },
                      .type = [&](DataType& type) { NameIn(type, writer); }});
  }

  void NameType(DataType& type, const TypeDefinition& writer) {
    if (type.kind == DataTypeKind::kEnum && !type.enum_base_name.empty()) {
      NameEnumBase(type, writer);
      return;
    }
    const DataType& written = *walk_.Written(type);
    const NamedType kNamed = Named(written, writer);
    if (kNamed.scope == nullptr || kNamed.is_object) return;
    if (written.scope_name.empty() && IsHidden(written.type_name, kNamed)) {
      const std::vector<std::string_view> kPath = PathTo(kNamed, names_);
      TakeWritten(written, type);
      if (kPath.empty()) {
        type.type_name = second_names_.Of(kNamed, type.type_name);
      } else {
        PutBeforeName(kPath, type);
      }
      ++written_;
    }
    Visit(kNamed.definition);
  }

  void NameEnumBase(DataType& type, const TypeDefinition& writer) {
    DataType base;
    base.kind = DataTypeKind::kNamed;
    base.type_name = type.enum_base_name;
    const NamedType kNamed = Named(base, writer);
    if (kNamed.scope == nullptr || kNamed.is_object) return;
    if (IsHidden(base.type_name, kNamed)) {
      type.enum_base_name = second_names_.Of(kNamed, base.type_name);
      ++written_;
    }
    Visit(kNamed.definition);
  }

  void NameInExpr(Expr& name, const TypeDefinition& writer) {
    const DataType kSpelled = TypeNamedByExpr(name);
    if (kSpelled.kind != DataTypeKind::kNamed) return;
    const NamedType kNamed = Named(kSpelled, writer);
    if (kNamed.scope == nullptr || kNamed.is_object) return;
    if (!kNamed.is_class && HasNoScope(kSpelled) &&
        IsHidden(kSpelled.type_name, kNamed)) {
      name.text = second_names_.Of(kNamed, kSpelled.type_name);
      name.scope_prefix = {};
      if (name.kind == ExprKind::kIdentifier)
        name.written_name = kSpelled.type_name;
    }
    Visit(kNamed.definition);
  }

  NamedType Named(const DataType& type, const TypeDefinition& writer) {
    const NamedType* stands_for = second_names_.StandsFor(type.type_name);
    return stands_for != nullptr ? *stands_for : walk_.NamedIn(type, writer);
  }

  bool IsHidden(std::string_view name, const NamedType& named) {
    if (second_names_.StandsFor(name) != nullptr) return false;
    const NameScope* declared = walk_.DeclaredFor(name, *reader_->scope);
    return declared != nullptr && declared != named.scope;
  }

  const TypeDefinitions& definitions_;
  TypeNameWalk& walk_;
  const ScopeNames& names_;
  SecondTypeNames& second_names_;
  Arena& arena_;
  const TypeDefinition* reader_ = nullptr;
  std::size_t written_ = 0;
  std::unordered_set<const TypeDefinition*> visited_;
};

}  // namespace

void NameHiddenTypes(const TypeDefinitions& definitions, TypeNameWalk& walk,
                     const ScopeNames& names, SecondTypeNames& second_names,
                     Arena& arena) {
  HiddenTypeNames(definitions, walk, names, second_names, arena).Name();
}

}  // namespace delta
