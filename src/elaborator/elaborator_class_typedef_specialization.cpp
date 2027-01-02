#include "elaborator/elaborator_class_typedef_specialization.h"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

#include "common/arena.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {
namespace {

struct SpecializationBindings {
  std::unordered_map<std::string_view, DataType> types;
  ScopeMap scope;
  std::unordered_set<std::string_view> given;
  std::vector<ParameterValue> values;
};

}  // namespace

const DataType* ArgumentFor(const std::vector<DataType>& args, size_t index,
                            std::string_view name) {
  bool named = std::any_of(args.begin(), args.end(), [](const DataType& a) {
    return !a.param_arg_name.empty();
  });
  if (!named) return index < args.size() ? &args[index] : nullptr;
  for (const DataType& a : args) {
    if (a.param_arg_name == name) return &a;
  }
  return nullptr;
}

bool GivesArgument(const DataType* arg) {
  return arg != nullptr && (arg->kind != DataTypeKind::kImplicit ||
                            arg->type_ref_expr != nullptr);
}

DataType TypeParamActual(const ClassDecl* cls, size_t index,
                         const DataType* arg) {
  if (GivesArgument(arg)) {
    DataType actual = *arg;
    if (actual.kind == DataTypeKind::kNamed) actual.type_ref_expr = nullptr;
    return actual;
  }
  return cls->param_types[index];
}

static std::optional<ParameterValue> RealHeldBy(const DataType& type,
                                                const ValueWritten& written) {
  return ConstEvalReal(written.value, written.constants)
      .transform([&type](double value) {
        const double kHeld =
            type.kind == DataTypeKind::kShortreal
                ? static_cast<double>(static_cast<float>(value))
                : value;
        return ParameterValue{
            .held = kHeld, .width_taken = 0, .high_words = {}};
      });
}

static std::optional<ParameterValue> ValueThatGivesItsType(
    const DataType& type, const ValueWritten& written) {
  if (HoldsRealValue(type, written.value)) return RealHeldBy(type, written);
  return ConstEvalFull(written.value, written.constants)
      .transform([&type](const ConstVal& folded) {
        const ConstVal kHeld = NormalizeConstVal(
            folded.value, folded.width, type.is_signed || folded.is_signed);
        return ParameterValue{.held = kHeld.value,
                              .width_taken = kHeld.width,
                              .high_words = folded.high_words};
      });
}

std::optional<int64_t> WholeNumberIn(const ParameterValue& value) {
  if (const auto* const kHeld = std::get_if<int64_t>(&value.held))
    return *kHeld;
  const double kReal = std::get<double>(value.held);
  const int64_t kNearest = std::llround(kReal);
  return static_cast<double>(kNearest) == kReal
             ? std::optional<int64_t>(kNearest)
             : std::nullopt;
}

std::optional<ParameterValue> ValueHeldIn(const ParamTypeShape& shape,
                                          const ValueWritten& written) {
  const std::optional<ConstVal> kFolded =
      shape.width == 0
          ? ConstEvalFull(written.value, written.constants)
          : FoldInParamShape(written.value, shape, written.constants);
  return kFolded.transform([](const ConstVal& held) {
    return ParameterValue{
        .held = held.value, .width_taken = 0, .high_words = held.high_words};
  });
}

std::optional<ParameterValue> ValueHeldBy(const DataType& type,
                                          const ScopeMap& around_type,
                                          const ValueWritten& written) {
  if (written.value == nullptr) return std::nullopt;
  if (TakesItsRangeFromItsValue(type))
    return ValueThatGivesItsType(type, written);
  const ParamTypeShape kShape = ShapeOfParamType(type, around_type);
  return kShape.holds_real ? RealHeldBy(type, written)
                           : ValueHeldIn(kShape, written);
}

const Expr* ValueGivenBy(const DataType& arg, NameOfValue& written) {
  if (arg.type_ref_expr != nullptr) return arg.type_ref_expr;
  if (arg.kind != DataTypeKind::kNamed || !arg.outer_scope_names.empty() ||
      !arg.specialized_scopes.empty()) {
    return nullptr;
  }
  written.name.kind = ExprKind::kIdentifier;
  written.name.text = arg.type_name;
  if (arg.scope_name.empty() || arg.scope_name == "$unit") {
    written.name.scope_prefix = arg.scope_name;
    return &written.name;
  }
  written.scope.kind = ExprKind::kIdentifier;
  written.scope.text = arg.scope_name;
  written.access.kind = ExprKind::kMemberAccess;
  written.access.is_scope_resolution = true;
  written.access.lhs = &written.scope;
  written.access.rhs = &written.name;
  return &written.access;
}

namespace {

DataType InDeclaringModule(const DataType& type, const TypedefMap& typedefs) {
  const std::vector<const DataType*> kChain = TypesInChain(type, typedefs);
  const auto kEnd = std::ranges::find_if(kChain, [](const DataType* at) {
    return at->kind != DataTypeKind::kNamed || !at->scope_name.empty() ||
           at->packed_dim_left != nullptr;
  });
  return kEnd == kChain.end() ? *kChain.back() : **kEnd;
}

const DataType* TypeOfParameter(const DataType* declared,
                                const SpecializationBindings& bound) {
  if (declared->kind != DataTypeKind::kNamed || !declared->scope_name.empty() ||
      declared->packed_dim_left != nullptr) {
    return declared;
  }
  const auto kGiven = bound.types.find(declared->type_name);
  return kGiven == bound.types.end() ? declared : &kGiven->second;
}

bool NamesWellFormed(const ClassDecl* cls, const std::vector<DataType>& args) {
  std::unordered_set<std::string_view> assigned;
  for (const DataType& a : args) {
    if (a.param_arg_name.empty()) continue;
    bool declared = std::any_of(
        cls->params.begin(), cls->params.end(),
        [&a](const auto& param) { return param.first == a.param_arg_name; });
    if (!declared || !assigned.insert(a.param_arg_name).second) return false;
  }
  return true;
}

bool BindValue(const ClassDecl& cls, size_t index, const DataType* arg,
               const ScopeMap& module_scope, SpecializationBindings& bound) {
  const auto& [kName, kDefaultValue] = cls.params[index];
  const bool kGiven = GivesArgument(arg);
  NameOfValue name;
  const std::optional<ParameterValue> kHeld =
      ValueHeldBy(*TypeOfParameter(&cls.param_types[index], bound), bound.scope,
                  {kGiven ? ValueGivenBy(*arg, name) : kDefaultValue,
                   kGiven ? module_scope : bound.scope});
  if (!kHeld) return false;
  const std::optional<int64_t> kWhole = WholeNumberIn(*kHeld);
  if (!kWhole) return false;
  bound.scope[kName] = *kWhole;
  bound.values.push_back(*kHeld);
  return true;
}

void BindBodyConstants(const ClassDecl& cls, SpecializationBindings& bound) {
  const EnumTypeVisitor kBindLabels = BindingLabelsIn(bound.scope);
  for (const ClassMember* member : cls.members) {
    ForEachEnumTypeOfMember(*member, kBindLabels);
    if (!member->is_param) continue;
    const std::optional<std::int64_t> kValue =
        ValueHeldBy(*TypeOfParameter(&member->data_type, bound), bound.scope,
                    {member->init_expr, bound.scope})
            .and_then(WholeNumberIn);
    bound.scope.erase(member->name);
    if (kValue) bound.scope.emplace(member->name, *kValue);
  }
}

std::optional<SpecializationBindings> BindSpecialization(
    const ClassDecl* cls, const std::vector<DataType>& args,
    const ScopeMap& module_scope, const TypedefMap& typedefs) {
  if (!NamesWellFormed(cls, args)) return std::nullopt;
  SpecializationBindings bound;
  bound.scope = module_scope;
  const EnumTypeVisitor kBindLabels = BindingLabelsIn(bound.scope);
  for (size_t i = 0; i < cls->params.size(); ++i) {
    ForEachEnumTypeIn(cls->param_types[i], kBindLabels);
    const std::string_view kName = cls->params[i].first;
    const DataType* arg = ArgumentFor(args, i, kName);
    if (cls->type_param_names.count(kName) != 0) {
      DataType type = TypeParamActual(cls, i, arg);
      if (type.kind == DataTypeKind::kImplicit) return std::nullopt;
      bound.types[kName] = InDeclaringModule(type, typedefs);
      if (GivesArgument(arg)) bound.given.insert(kName);
      continue;
    }
    if (!BindValue(*cls, i, arg, module_scope, bound)) return std::nullopt;
  }
  return bound;
}

}  // namespace

static Expr* IntLiteral(int64_t value, Arena& arena) {
  auto* e = arena.Create<Expr>();
  e->kind = ExprKind::kIntegerLiteral;
  e->int_val = value;
  return e;
}

static Expr* FoldedBound(const Expr* bound, const ScopeMap& scope,
                         Arena& arena) {
  auto value = ConstEvalInt(bound, scope);
  return value ? IntLiteral(*value, arena) : nullptr;
}

bool FoldPackedDims(DataType& type, const ScopeMap& scope, Arena& arena) {
  if (type.packed_dim_left != nullptr) {
    type.packed_dim_left = FoldedBound(type.packed_dim_left, scope, arena);
    type.packed_dim_right = FoldedBound(type.packed_dim_right, scope, arena);
    if (type.packed_dim_left == nullptr || type.packed_dim_right == nullptr)
      return false;
  }
  for (auto& [left, right] : type.extra_packed_dims) {
    left = FoldedBound(left, scope, arena);
    right = FoldedBound(right, scope, arena);
    if (left == nullptr || right == nullptr) return false;
  }
  return true;
}

namespace {

bool IsAssociativeDim(const Expr* dim) {
  return (dim->kind == ExprKind::kIdentifier && dim->text == "*") ||
         IndexDimType(dim).has_value();
}

std::optional<Expr*> FoldedUnpackedDim(Expr* dim, const ScopeMap& scope,
                                       Arena& arena) {
  if (dim == nullptr || IsQueueDim(dim)) return dim;
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon) {
    auto* range = arena.Create<Expr>(*dim);
    range->lhs = FoldedBound(dim->lhs, scope, arena);
    range->rhs = FoldedBound(dim->rhs, scope, arena);
    if (range->lhs == nullptr || range->rhs == nullptr) return std::nullopt;
    return range;
  }
  Expr* size = FoldedBound(dim, scope, arena);
  if (size == nullptr && !IsAssociativeDim(dim)) return std::nullopt;
  return size != nullptr ? size : dim;
}

std::optional<std::vector<Expr*>> FoldUnpackedDims(
    const std::vector<Expr*>& dims, const ScopeMap& scope, Arena& arena) {
  std::vector<Expr*> folded;
  for (Expr* dim : dims) {
    std::optional<Expr*> one = FoldedUnpackedDim(dim, scope, arena);
    if (!one) return std::nullopt;
    folded.push_back(*one);
  }
  return folded;
}

bool SubstituteTypeParam(SpecializedClassType& spec,
                         const SpecializationBindings& bound) {
  DataType& type = spec.type;
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty())
    return true;
  auto actual = bound.types.find(type.type_name);
  if (actual == bound.types.end()) return true;
  if (type.packed_dim_left != nullptr) return false;
  spec.names_argument = bound.given.count(actual->first) != 0;
  type = actual->second;
  return true;
}

const ModuleItem* ClassTypedefItem(const ClassDecl* cls,
                                   std::string_view name) {
  for (const auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kTypedef && m->name == name)
      return m->typedef_item;
  }
  return nullptr;
}

const SpecializedScope* ScopeBoundBy(const ClassDecl& cls,
                                     const SpecializationBindings& bound,
                                     Arena& arena) {
  auto* scope = arena.Create<SpecializedScope>();
  scope->values = bound.values;
  for (const auto& [kName, kDefault] : cls.params) {
    if (cls.type_param_names.contains(kName))
      scope->types.push_back(bound.types.at(kName));
  }
  return scope;
}

struct SpecializationCtx {
  const ClassDecl* cls;
  const SpecializationBindings& bound;
  Arena& arena;
  const SpecializedScope* scope = ScopeBoundBy(*cls, bound, arena);
};

std::optional<SpecializedClassType> SpecializeType(
    const DataType& type, const std::vector<Expr*>& unpacked_dims,
    const SpecializationCtx& ctx);

void SetMemberType(StructMember& m, const SpecializedClassType& spec,
                   Arena& arena) {
  const DataType& type = spec.type;
  m.type_kind = type.kind;
  m.is_signed = type.is_signed;
  m.packed_dim_left = type.packed_dim_left;
  m.packed_dim_right = type.packed_dim_right;
  m.extra_packed_dims = type.extra_packed_dims;
  m.type_name = type.type_name;
  m.scope_name = type.scope_name;
  m.outer_scope_names = type.outer_scope_names;
  bool whole = type.kind == DataTypeKind::kStruct ||
               type.kind == DataTypeKind::kUnion ||
               type.kind == DataTypeKind::kEnum;
  m.nested_type = whole ? arena.Create<DataType>(type) : nullptr;
  m.resolved_width = 0;
  m.unpacked_dims = spec.unpacked_dims;
}

bool SpecializeMembers(DataType& type, const SpecializationCtx& ctx) {
  for (StructMember& m : type.struct_members) {
    auto spec = SpecializeType(MemberWrittenType(m), m.unpacked_dims, ctx);
    if (!spec) return false;
    SetMemberType(m, *spec, ctx.arena);
  }
  return true;
}

bool NamesAParameterOf(const ClassDecl& cls, const Expr* value) {
  return std::ranges::any_of(cls.params,
                             [value](const auto& param) {
                               return ExprContainsIdent(value, param.first);
                             }) ||
         std::ranges::any_of(cls.members, [value](const ClassMember* member) {
           return member->is_param && ExprContainsIdent(value, member->name);
         });
}

DataType SpecializedArgument(const DataType& arg,
                             const SpecializationCtx& ctx) {
  DataType given = arg;
  if (arg.type_ref_expr != nullptr) {
    if (!NamesAParameterOf(*ctx.cls, arg.type_ref_expr)) return given;
    Expr* folded = FoldedBound(arg.type_ref_expr, ctx.bound.scope, ctx.arena);
    if (folded != nullptr) given.type_ref_expr = folded;
    return given;
  }
  std::optional<SpecializedClassType> own = SpecializeType(arg, {}, ctx);
  if (!own || !own->unpacked_dims.empty()) return given;
  given = std::move(own->type);
  given.param_arg_name = arg.param_arg_name;
  return given;
}

std::optional<SpecializedClassType> FollowClassTypedef(
    const DataType& type, const SpecializationCtx& ctx) {
  bool names_typedef = type.kind == DataTypeKind::kNamed &&
                       type.scope_name.empty() &&
                       ctx.bound.types.count(type.type_name) == 0;
  const ModuleItem* td =
      names_typedef ? ClassTypedefItem(ctx.cls, type.type_name) : nullptr;
  if (td == nullptr) {
    SpecializedClassType own{type, {}};
    for (DataType& arg : own.type.type_params)
      arg = SpecializedArgument(arg, ctx);
    return own;
  }
  if (type.packed_dim_left != nullptr) return std::nullopt;
  return SpecializeType(td->typedef_type, td->unpacked_dims, ctx);
}

std::optional<SpecializedClassType> SpecializeType(
    const DataType& type, const std::vector<Expr*>& unpacked_dims,
    const SpecializationCtx& ctx) {
  auto named = FollowClassTypedef(type, ctx);
  if (!named) return std::nullopt;
  SpecializedClassType spec = *named;
  if (!SubstituteTypeParam(spec, ctx.bound)) return std::nullopt;
  if (!FoldPackedDims(spec.type, ctx.bound.scope, ctx.arena))
    return std::nullopt;
  FoldEnumValues(spec.type, ctx.bound.scope, ctx.arena);
  if (!SpecializeMembers(spec.type, ctx)) return std::nullopt;
  if (WritesAStructure(type)) {
    spec.type.origin = {
        .instance = {}, .block = {}, .specialization = ctx.scope};
  }
  auto own = FoldUnpackedDims(unpacked_dims, ctx.bound.scope, ctx.arena);
  if (!own) return std::nullopt;
  if (own->empty()) return spec;
  if (!spec.unpacked_dims.empty()) return std::nullopt;
  spec.unpacked_dims = *own;
  return spec;
}

std::optional<std::pair<const ClassDecl*, const std::vector<DataType>*>>
SpecializedClass(const DataType& dtype, const CompilationUnit* unit,
                 const TypedefMap& typedefs) {
  if (!OuterScopePrefixes(dtype).empty()) {
    const ClassDecl* cls = ClassOfChainedScope(dtype, unit);
    if (cls == nullptr) return std::nullopt;
    return std::make_pair(cls, &dtype.type_params);
  }
  if (const ClassDecl* cls = FindClassDecl(dtype.scope_name, unit))
    return std::make_pair(cls, &dtype.type_params);
  std::vector<std::string_view> scopes;
  for (const DataType* type : TypesNamed(dtype.scope_name, typedefs)) {
    if (type->kind != DataTypeKind::kNamed) break;
    if (const ClassDecl* cls = ClassSeenFrom(*type, scopes, unit))
      return std::make_pair(cls, &ArgumentsOfLastName(*type));
    if (!type->scope_name.empty()) scopes = ScopesBeforeName(*type);
  }
  return std::nullopt;
}

}  // namespace

std::optional<SpecializedClassType> SpecializeClassScopedType(
    const DataType& dtype, const CompilationUnit* unit,
    const ScopeMap& module_scope, const TypedefMap& typedefs, Arena& arena) {
  if (dtype.kind != DataTypeKind::kNamed || dtype.scope_name.empty())
    return std::nullopt;
  auto specialized = SpecializedClass(dtype, unit, typedefs);
  if (!specialized) return std::nullopt;
  const auto [kCls, kArgs] = *specialized;
  if (kCls->params.empty()) return std::nullopt;
  const ModuleItem* td = ClassTypedefItem(kCls, dtype.type_name);
  if (td == nullptr) return std::nullopt;
  auto bound = BindSpecialization(kCls, *kArgs, module_scope, typedefs);
  if (!bound) return std::nullopt;
  BindBodyConstants(*kCls, *bound);
  auto spec = SpecializeType(td->typedef_type, td->unpacked_dims,
                             {kCls, *bound, arena});
  if (!spec) return std::nullopt;
  spec->type.is_const = dtype.is_const;
  if (spec->type.kind == DataTypeKind::kNamed)
    spec->type.specialized_from = arena.Create<DataType>(dtype);
  std::vector<DataType>& scopes = spec->type.specialized_scopes;
  scopes.insert(scopes.begin(), dtype.specialized_scopes.begin(),
                dtype.specialized_scopes.end());
  return spec;
}

bool SpecializeClassScopedTypedef(ModuleItem* item, const CompilationUnit* unit,
                                  const ScopeMap& module_scope,
                                  const TypedefMap& typedefs, Arena& arena) {
  auto spec = SpecializeClassScopedType(item->data_type, unit, module_scope,
                                        typedefs, arena);
  if (!spec) return false;
  if (!spec->unpacked_dims.empty() && !item->unpacked_dims.empty())
    return false;
  item->data_type = spec->type;
  if (!spec->unpacked_dims.empty()) item->unpacked_dims = spec->unpacked_dims;
  return true;
}

void SpecializeClassScopedTypeDeclaration(ModuleItem* item,
                                          const CompilationUnit* unit,
                                          const ScopeMap& module_scope,
                                          const TypedefMap& typedefs,
                                          Arena& arena) {
  auto spec = SpecializeClassScopedType(item->typedef_type, unit, module_scope,
                                        typedefs, arena);
  if (!spec) return;
  item->typedef_type = spec->type;
  item->unpacked_dims.insert(item->unpacked_dims.end(),
                             spec->unpacked_dims.begin(),
                             spec->unpacked_dims.end());
}

void ResolveClassScopedFormalTypes(ModuleItem& item,
                                   const CompilationUnit* unit,
                                   const ScopeMap& module_scope,
                                   const TypedefMap& typedefs, Arena& arena) {
  for (size_t i = 0; i < item.prop_formal_types.size(); ++i) {
    DataType* type = item.prop_formal_types[i];
    if (type == nullptr || type->scope_name.empty()) continue;
    std::optional<SpecializedClassType> spec =
        SpecializeClassScopedType(*type, unit, module_scope, typedefs, arena);
    if (spec.has_value()) {
      *type = spec->type;
      item.prop_formal_unpacked_dims[i] = spec->unpacked_dims;
      continue;
    }
    const ModuleItem* declared =
        FindClassScopedTypedefItem(type->scope_name, type->type_name, unit);
    if (declared == nullptr) continue;
    *type = declared->typedef_type;
    item.prop_formal_unpacked_dims[i] = declared->unpacked_dims;
  }
}

std::optional<BoundArguments> ArgumentsOf(
    const ClassSpecialization& specialization, const ScopeMap& module_scope,
    const TypedefMap& typedefs) {
  const ClassDecl& cls = *specialization.cls;
  std::optional<SpecializationBindings> bound =
      BindSpecialization(&cls, *specialization.args, module_scope, typedefs);
  if (!bound) return std::nullopt;
  BoundArguments arguments;
  for (const auto& param : cls.params) {
    const std::string_view kName = param.first;
    if (cls.type_param_names.contains(kName)) {
      arguments.types.push_back(bound->types[kName]);
    } else {
      arguments.values.push_back(bound->scope[kName]);
    }
  }
  return arguments;
}

bool SameArguments(const BoundArguments& a, const BoundArguments& b) {
  return a.values == b.values &&
         std::ranges::equal(a.types, b.types,
                            [](const DataType& one, const DataType& other) {
                              return TypesMatch(one, other);
                            });
}

std::optional<bool> SameSpecialization(const ClassSpecialization& a,
                                       const ClassSpecialization& b,
                                       const ScopeMap& module_scope,
                                       const TypedefMap& typedefs) {
  if (a.cls != b.cls) return false;
  const std::optional<BoundArguments> kOfA =
      ArgumentsOf(a, module_scope, typedefs);
  const std::optional<BoundArguments> kOfB =
      ArgumentsOf(b, module_scope, typedefs);
  if (!kOfA || !kOfB) return std::nullopt;
  return SameArguments(*kOfA, *kOfB);
}

std::optional<SpecializedClassType> SpecializedMemberType(
    const ClassSpecialization& handle, const SpecializedClassType& written,
    const ScopeMap& module_scope, const TypedefMap& typedefs, Arena& arena) {
  auto bound =
      BindSpecialization(handle.cls, *handle.args, module_scope, typedefs);
  if (!bound) return std::nullopt;
  return SpecializeType(written.type, written.unpacked_dims,
                        {handle.cls, *bound, arena});
}

static std::optional<DataType> ExtendsArgument(
    const DataType& written, const ClassDecl* cls,
    const SpecializationBindings& bound, Arena& arena) {
  if (written.type_ref_expr != nullptr) {
    std::optional<int64_t> value =
        ConstEvalInt(written.type_ref_expr, bound.scope);
    if (!value) return std::nullopt;
    DataType arg;
    arg.type_ref_expr = IntLiteral(*value, arena);
    arg.param_arg_name = written.param_arg_name;
    return arg;
  }
  std::optional<SpecializedClassType> type =
      SpecializeType(written, {}, {cls, bound, arena});
  if (!type) return std::nullopt;
  type->type.param_arg_name = written.param_arg_name;
  return std::move(type->type);
}

const std::vector<DataType>* SpecializedExtendsArguments(
    const ClassSpecialization& handle, const ScopeMap& module_scope,
    const TypedefMap& typedefs, Arena& arena) {
  if (handle.cls->params.empty()) return &handle.cls->base_class_type_params;
  auto bound =
      BindSpecialization(handle.cls, *handle.args, module_scope, typedefs);
  if (!bound) return nullptr;
  auto* args = arena.Create<std::vector<DataType>>();
  for (const DataType& written : handle.cls->base_class_type_params) {
    std::optional<DataType> arg =
        ExtendsArgument(written, handle.cls, *bound, arena);
    if (!arg) return nullptr;
    args->push_back(std::move(*arg));
  }
  return args;
}

}  // namespace delta
