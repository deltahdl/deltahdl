#include "elaborator/interface_typedef_forms.h"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/interface_port_typedef.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_name_paths.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/member_type.h"

namespace delta {

namespace {

const ModuleDecl* DesignElementAround(const NameScope* scope) {
  while (scope != nullptr && scope->module == nullptr) scope = scope->outer;
  return scope == nullptr ? nullptr : scope->module;
}

bool IsTypedefOfAnInterface(const TypeDefinition& definition) {
  const ModuleDecl* const kDecl = definition.scope->module;
  return kDecl != nullptr && kDecl->decl_kind == ModuleDeclKind::kInterface &&
         !definition.is_parameter;
}

bool IsInAParameterizedClass(const NameScope* scope) {
  while (scope != nullptr &&
         (scope->cls == nullptr || scope->cls->params.empty()))
    scope = scope->outer;
  return scope != nullptr;
}

class InterfaceTypedefForms {
 public:
  InterfaceTypedefForms(const NamedTypes& types, TypeNameWalk& walk,
                        Arena& arena)
      : types_(types), walk_(walk), arena_(arena) {}

  void WriteOut() {
    for (const TypeDefinition& definition : types_.definitions.All()) {
      if (!IsTypedefOfAnInterface(definition)) continue;
      auto* form = arena_.Create<ModuleItem>(*definition.item);
      is_whole_ = true;
      WriteType(form->typedef_type, form->unpacked_dims, definition);
      if (is_whole_) definition.item->typedef_through_port = form;
    }
  }

 private:
  void WriteType(DataType& type, std::vector<Expr*>& dims,
                 const TypeDefinition& writer) {
    const std::size_t kFollowed = followed_.size();
    const TypeDefinition* at = &writer;
    followed_.push_back(at);
    WriteIndexTypes(dims, *at);
    while (const TypeDefinition* next = Followed(type, dims, *at)) {
      type = WithElementType(type, *next->type);
      Append(next->item->unpacked_dims, *next, dims);
      at = next;
      followed_.push_back(at);
    }
    WriteParts(type, *at);
    followed_.resize(kFollowed);
  }

  void Append(std::vector<Expr*> taken, const TypeDefinition& writer,
              std::vector<Expr*>& dims) {
    WriteIndexTypes(taken, writer);
    dims.insert(dims.end(), taken.begin(), taken.end());
  }

  const TypeDefinition* Followed(DataType& type, std::vector<Expr*>& dims,
                                 const TypeDefinition& at) {
    const ModuleDecl* const kHolder =
        DesignElementAround(IsInterfaceBased(at) ? at.scope : nullptr);
    if (kHolder != nullptr) return Unfollowed(ThroughPort(at, *kHolder));
    if (type.type_ref_expr != nullptr && !TakeOperand(type, dims, at))
      is_whole_ = false;
    const NamedType kNamed = walk_.NamedIn(type, at);
    if (kNamed.scope == nullptr) return nullptr;
    const std::vector<std::string_view> kPath = PathTo(kNamed, types_.names);
    if (!kPath.empty() && !is_base_) {
      PutBeforeName(kPath, type);
      return nullptr;
    }
    if (kNamed.definition == nullptr || IsInAParameterizedClass(kNamed.scope))
      return nullptr;
    const bool kMayBeOverridden = kNamed.definition->is_parameter &&
                                  !kNamed.definition->item->is_localparam;
    return Unfollowed(kMayBeOverridden ? nullptr : kNamed.definition);
  }

  const TypeDefinition* Unfollowed(const TypeDefinition* next) {
    const bool kLeadsBack = std::ranges::contains(followed_, next);
    leads_back_ |= kLeadsBack;
    is_whole_ &= next != nullptr && !kLeadsBack;
    return kLeadsBack ? nullptr : next;
  }

  const TypeDefinition* ThroughPort(const TypeDefinition& based,
                                    const ModuleDecl& holder) const {
    const InterfacePortType kTaken = InterfacePortTypedef(
        *based.item, holder, {}, [this](std::string_view name) {
          return DesignElementAround(types_.scopes.ModuleNamed(name));
        });
    return kTaken.typedef_item == nullptr
               ? nullptr
               : types_.definitions.Of(&kTaken.typedef_item->typedef_type);
  }

  bool NamesAType(const DataType& type, const TypeDefinition& at) {
    const DataType& written = *walk_.Written(type);
    if (written.kind != DataTypeKind::kNamed)
      return written.kind != DataTypeKind::kImplicit;
    const NamedType kNamed = walk_.NamedIn(written, at);
    return kNamed.definition != nullptr || kNamed.is_class;
  }

  bool TakeOperand(DataType& type, std::vector<Expr*>& dims,
                   const TypeDefinition& at) {
    const DataType kWritten = *walk_.Written(type);
    if (NamesAType(type, at)) {
      type = kWritten;
      return type.type_ref_expr == nullptr;
    }
    const NameScope* const kDeclarer = walk_.NamedIn(kWritten, at).scope;
    if (kDeclarer == nullptr || kDeclarer->module == nullptr) return false;
    Append(ResolveScopeTypeRef(type, kDeclarer->module->items, arena_), at,
           dims);
    return type.type_ref_expr == nullptr;
  }

  void WriteIndexTypes(std::vector<Expr*>& dims, const TypeDefinition& at) {
    for (Expr*& dim : dims) {
      std::optional<DataType> index = IndexDimType(dim);
      if (!index) continue;
      const bool kIsWritten =
          index->type_ref_expr == nullptr &&
          (index->kind != DataTypeKind::kNamed || !NamesAType(*index, at));
      if (kIsWritten) continue;
      std::vector<Expr*> none;
      WriteType(*index, none, at);
      auto* written = arena_.Create<Expr>();
      written->kind = ExprKind::kTypeRef;
      written->range = dim->range;
      written->text = index->type_name;
      written->type_value = arena_.Create<DataType>(std::move(*index));
      dim = written;
    }
  }

  void WriteParts(DataType& type, const TypeDefinition& at) {
    for (StructMember& member : type.struct_members) {
      DataType of_member = TypeOfMember(member);
      WriteType(of_member, member.unpacked_dims, at);
      GiveMemberType(member, of_member, arena_);
    }
    WriteArguments(type.type_params, at);
    for (DataType& scope : type.specialized_scopes)
      WriteArguments(scope.type_params, at);
    if (type.kind == DataTypeKind::kEnum && !type.enum_base_name.empty())
      WriteEnumerationBase(type, at);
  }

  void WriteArgument(DataType& given, const TypeDefinition& at) {
    const DataType kNamed = given;
    const bool kWholeBefore = is_whole_;
    const bool kLedBackBefore = std::exchange(leads_back_, false);
    WriteType(given, given.operand_unpacked_dims, at);
    if (leads_back_) {
      given = kNamed;
      is_whole_ = kWholeBefore;
    }
    leads_back_ = kLedBackBefore;
  }

  void WriteArguments(std::vector<DataType>& arguments,
                      const TypeDefinition& at) {
    for (DataType& given : arguments) {
      if (NamesAType(given, at)) {
        WriteArgument(given, at);
      } else {
        is_whole_ &= given.type_ref_expr != nullptr &&
                     given.type_ref_expr->kind == ExprKind::kIntegerLiteral;
      }
    }
  }

  void WriteEnumerationBase(DataType& type, const TypeDefinition& at) {
    DataType base = EnumBaseType(type);
    base.packed_dim_left = type.packed_dim_left;
    base.packed_dim_right = type.packed_dim_right;
    std::vector<Expr*> none;
    is_base_ = true;
    WriteType(base, none, at);
    is_base_ = false;
    type.enum_base_kind = base.kind;
    type.enum_base_name = base.type_name;
    type.is_signed = base.is_signed;
    type.packed_dim_left = base.packed_dim_left;
    type.packed_dim_right = base.packed_dim_right;
    type.extra_packed_dims = base.extra_packed_dims;
  }

  const NamedTypes& types_;
  TypeNameWalk& walk_;
  Arena& arena_;
  std::vector<const TypeDefinition*> followed_;
  bool is_whole_ = true;
  bool is_base_ = false;
  bool leads_back_ = false;
};

}  // namespace

void WriteOutInterfaceTypedefs(const NamedTypes& types, TypeNameWalk& walk,
                               Arena& arena) {
  InterfaceTypedefForms(types, walk, arena).WriteOut();
}

}  // namespace delta
