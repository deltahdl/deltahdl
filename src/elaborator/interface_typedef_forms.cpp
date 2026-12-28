#include "elaborator/interface_typedef_forms.h"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/interface_port_typedef.h"
#include "elaborator/net_data_type.h"
#include "elaborator/net_or_variable_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_name_paths.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/type_spelled_by.h"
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

DataType OfOperator(const Expr& written) {
  if (written.type_value != nullptr) return *written.type_value;
  DataType type;
  type.type_ref_expr = written.lhs;
  return type;
}

std::optional<DataType> WrittenIndexType(const Expr* dim) {
  if (dim != nullptr && dim->kind == ExprKind::kTypeRef)
    return OfOperator(*dim);
  return IndexDimType(dim);
}

bool IsOperator(const DataType& given) {
  return given.type_ref_expr != nullptr &&
         given.type_ref_expr->kind == ExprKind::kTypeRef;
}

Expr NameBehind(std::string_view prefix, std::string_view name) {
  Expr written;
  written.kind = ExprKind::kIdentifier;
  written.scope_prefix = prefix;
  written.text = name;
  return written;
}

bool TakesTheTypeOfItsValue(const ValueSymbol& symbol) {
  return symbol.constant == ConstantKind::kParameter &&
         symbol.type->kind == DataTypeKind::kImplicit &&
         symbol.type->type_ref_expr == nullptr &&
         symbol.type->packed_dim_left == nullptr;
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
    if (!kPath.empty() && !follows_paths_) {
      PutBeforeName(kPath, type);
      return nullptr;
    }
    if (kNamed.definition == nullptr || kNamed.definition->item == nullptr ||
        IsInAParameterizedClass(kNamed.scope))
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
    if (NamesAType(type, at)) {
      const DataType kWritten = *walk_.Written(type);
      type = kWritten;
      return type.type_ref_expr == nullptr;
    }
    const Expr& operand = *type.type_ref_expr;
    std::optional<DeclaredValue> value =
        operand.kind == ExprKind::kIdentifier
            ? Declared(SymbolBehind(operand.scope_prefix, operand.text, at), at)
            : ExpressionType(operand, at);
    if (!value) return false;
    AdoptReferencedType(type, value->type);
    type.written_type_ref = nullptr;
    dims.insert(dims.end(), value->dims.begin(), value->dims.end());
    return true;
  }

  ValueSymbol SymbolBehind(std::string_view prefix, std::string_view name,
                           const TypeDefinition& at) const {
    return types_.scopes.SymbolNamedBy(NameBehind(prefix, name), *at.scope);
  }

  std::optional<UnpackedArrayType> MemberThrough(const DataType& handle,
                                                 std::string_view name,
                                                 const TypeDefinition& at) {
    Expr cls = NameBehind(handle.scope_name, handle.type_name);
    Expr member = NameBehind({}, name);
    Expr access;
    access.kind = ExprKind::kMemberAccess;
    access.lhs = &cls;
    access.rhs = &member;
    return Declared(types_.scopes.SymbolNamedBy(access, *at.scope), at)
        .transform([](DeclaredValue value) {
          return UnpackedArrayType{std::move(value.type),
                                   std::move(value.dims)};
        });
  }

  std::optional<DeclaredValue> Declared(const ValueSymbol& symbol,
                                        const TypeDefinition& at) {
    if (symbol.type == nullptr || std::ranges::contains(read_, symbol.type))
      return std::nullopt;
    TypeDefinition declarer = at;
    declarer.scope = symbol.where;
    declarer.item = nullptr;
    read_.push_back(symbol.type);
    std::optional<DeclaredValue> value = DeclarationOf(symbol, declarer);
    read_.pop_back();
    return value;
  }

  std::optional<DeclaredValue> DeclarationOf(const ValueSymbol& symbol,
                                             const TypeDefinition& declarer) {
    if (TakesTheTypeOfItsValue(symbol)) return ValueOf(symbol, declarer);
    const ValueSymbol kNamed =
        SymbolBehind(symbol.type->scope_name, symbol.type->type_name, declarer);
    if (kNamed.type != nullptr && kNamed.kind == SymbolKind::kNoData)
      return NetValue(kNamed, *symbol.written_dims, declarer);
    DeclaredValue value{OfLogicWhereImplicit(*symbol.type),
                        *symbol.written_dims};
    WriteType(value.type, value.dims, declarer);
    return value;
  }

  std::optional<DeclaredValue> NetValue(const ValueSymbol& nettype,
                                        const std::vector<Expr*>& dims,
                                        const TypeDefinition& declarer) {
    return Declared(nettype, declarer).transform([&](DeclaredValue value) {
      value.dims.insert(value.dims.begin(), dims.begin(), dims.end());
      return value;
    });
  }

  std::optional<DeclaredValue> ValueOf(const ValueSymbol& parameter,
                                       const TypeDefinition& declarer) {
    if (parameter.is_overridable) return std::nullopt;
    std::optional<DeclaredValue> value =
        ExpressionType(*parameter.constant_value, declarer);
    if (value && IsIntegralType(value->type.kind)) {
      value->type = VectorType(
          EvalTypeWidth(value->type),
          value->type.is_signed || parameter.type->is_signed, true, arena_);
    }
    return value;
  }

  std::optional<DeclaredValue> ExpressionType(const Expr& operand,
                                              const TypeDefinition& at) {
    const bool kFollowedBefore = std::exchange(follows_paths_, true);
    std::optional<DeclaredValue> value = TypeOfExpression(operand, at);
    follows_paths_ = kFollowedBefore;
    return value;
  }

  std::optional<DeclaredValue> TypeOfExpression(const Expr& operand,
                                                const TypeDefinition& at) {
    const TypedefMap kNoTypes;
    const std::unordered_map<std::string_view, std::vector<Expr*>> kNoDims;
    const std::unordered_set<std::string_view> kNoClasses;
    const TypeShapeTables kTables{kNoTypes, kNoDims, kNoClasses};
    const ScopeMap kNoConstants;
    ExprTypeScope scope{
        [&](std::string_view name) {
          return Declared(SymbolBehind({}, name, at), at);
        },
        [&](const Expr* call) {
          return Declared(types_.scopes.SymbolNamedBy(*call->lhs, *at.scope),
                          at);
        },
        [&](const Expr* written) {
          return WrittenOut(OfOperator(*written), at);
        },
        kNoTypes,
        kNoConstants,
        arena_};
    scope.array_tables = &kTables;
    scope.class_member = [&](const DataType& handle, std::string_view name) {
      return MemberThrough(handle, name, at);
    };
    scope.scoped_value = [&](std::string_view prefix, std::string_view name) {
      return Declared(SymbolBehind(prefix, name, at), at);
    };
    scope.cast_type = [&](const Expr* target) -> std::optional<DataType> {
      const DataType kNamed = TypeSpelledBy(target);
      if (!NamesAType(kNamed, at)) return std::nullopt;
      return WrittenOut(kNamed, at);
    };
    return ExprSelfArrayType(&operand, scope)
        .transform([](UnpackedArrayType type) {
          return DeclaredValue{std::move(type.element), std::move(type.dims)};
        });
  }

  DataType WrittenOut(DataType type, const TypeDefinition& at) {
    std::vector<Expr*> dims;
    WriteType(type, dims, at);
    return type;
  }

  void WriteIndexTypes(std::vector<Expr*>& dims, const TypeDefinition& at) {
    for (Expr*& dim : dims) {
      std::optional<DataType> index = WrittenIndexType(dim);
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
    std::vector<Expr*> dims;
    if (IsOperator(given)) given = OfOperator(*given.type_ref_expr);
    WriteType(given, dims, at);
    given.operand_unpacked_dims = std::move(dims);
    given.param_arg_name = kNamed.param_arg_name;
    if (leads_back_) {
      given = kNamed;
      is_whole_ = kWholeBefore;
    }
    leads_back_ = kLedBackBefore;
  }

  void WriteArguments(std::vector<DataType>& arguments,
                      const TypeDefinition& at) {
    for (DataType& given : arguments) {
      if (IsOperator(given) || NamesAType(given, at)) WriteArgument(given, at);
    }
  }

  void WriteEnumerationBase(DataType& type, const TypeDefinition& at) {
    DataType base = EnumBaseType(type);
    base.packed_dim_left = type.packed_dim_left;
    base.packed_dim_right = type.packed_dim_right;
    std::vector<Expr*> none;
    const bool kFollowedBefore = std::exchange(follows_paths_, true);
    WriteType(base, none, at);
    follows_paths_ = kFollowedBefore;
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
  std::vector<const DataType*> read_;
  bool is_whole_ = true;
  bool follows_paths_ = false;
  bool leads_back_ = false;
};

}  // namespace

void WriteOutInterfaceTypedefs(const NamedTypes& types, TypeNameWalk& walk,
                               Arena& arena) {
  InterfaceTypedefForms(types, walk, arena).WriteOut();
}

}  // namespace delta
