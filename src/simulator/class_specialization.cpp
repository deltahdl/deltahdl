#include "simulator/class_specialization.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/scope_value_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_enum_members.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization_key.h"
#include "simulator/class_typedef_layout.h"
#include "simulator/declared_class_key.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_class_params.h"
#include "simulator/eval_class_scope_types.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"

namespace delta {

namespace {

std::vector<DataType> ScopeActuals(const Expr& base) {
  std::vector<DataType> actuals(base.elements.size());
  for (size_t i = 0; i < base.elements.size(); ++i) {
    actuals[i].type_ref_expr = base.elements[i];
    if (i < base.arg_names.size())
      actuals[i].param_arg_name = base.arg_names[i];
  }
  return actuals;
}

const DataType* BaseActual(const ClassDecl* decl,
                           const std::vector<DataType>& actuals) {
  if (decl->base_class.empty() ||
      decl->type_param_names.count(decl->base_class) == 0) {
    return nullptr;
  }
  for (size_t i = 0; i < decl->params.size(); ++i) {
    if (decl->params[i].first == decl->base_class)
      return ActualForParam(actuals, i, decl->base_class);
  }
  return nullptr;
}

const DataType* HolderActualFor(const ClassTypeInfo* holder,
                                std::string_view pname) {
  if (holder->param_actuals == nullptr) return nullptr;
  const ClassDecl* decl = holder->decl;
  for (size_t i = 0; i < decl->params.size(); ++i) {
    if (decl->params[i].first == pname)
      return ActualForParam(*holder->param_actuals, i, pname);
  }
  return nullptr;
}

const ClassTypeInfo* HolderScopeClass(const ClassTypeInfo* holder,
                                      const DataType& actual, SimContext& ctx) {
  if (!actual.type_params.empty() || !actual.scope_name.empty()) return nullptr;
  for (const ClassTypeInfo* level = holder; level != nullptr;
       level = level->parent) {
    if (const ClassTypeInfo* cls = ctx.FindClassType(
            std::string(level->name) + "::" + std::string(actual.type_name)))
      return cls;
  }
  return nullptr;
}

void QualifyHolderTypedef(const ClassTypeInfo* holder, DataType& actual) {
  if (!actual.type_params.empty() || !actual.scope_name.empty()) return;
  if (ClassScopeTypedefItem(holder, actual.type_name) == nullptr) return;
  actual.scope_name = holder->name;
}

std::string_view GenericNameOf(std::string_view name) {
  return name.substr(0, name.find("#("));
}

}  // namespace

ClassTypeInfo* SpecializationUnderOwnParams(
    const ClassTypeInfo* info, ClassTypeInfo* generic,
    const std::vector<DataType>& written, SimContext& ctx, Arena& arena) {
  const ClassDecl* decl = info->decl;
  if (!info->package.empty()) ctx.PushScope(info->package);
  ctx.PushScope();
  for (size_t i = 0; i < decl->params.size(); ++i) {
    std::string_view pname = decl->params[i].first;
    if (decl->type_param_names.count(pname) != 0) continue;
    auto entry = info->static_properties.find(std::string(pname));
    if (entry == info->static_properties.end()) continue;
    Variable* local = ctx.CreateLocalVariable(pname, entry->second.width);
    local->value = entry->second;
    ShapeClassParamLocal(decl, i, local, ctx, arena);
  }
  ClassTypeInfo* spec = SpecializationOf(
      generic, ActualsUnderSpecialization(info, written, ctx), ctx, arena);
  ctx.PopScope();
  if (!info->package.empty()) ctx.PopScope();
  return spec;
}

namespace {

ClassTypeInfo* BaseUnderOwnParams(const ClassTypeInfo* info,
                                  ClassTypeInfo* base, SimContext& ctx,
                                  Arena& arena) {
  return SpecializationUnderOwnParams(
      info, base, info->decl->base_class_type_params, ctx, arena);
}

void BindSpecializationBase(ClassTypeInfo* spec,
                            const std::vector<DataType>& actuals,
                            SimContext& ctx, Arena& arena) {
  const ClassDecl* decl = spec->decl;
  if (!decl->base_class_type_params.empty() &&
      decl->type_param_names.count(decl->base_class) == 0) {
    ClassTypeInfo* base =
        spec->parent != nullptr
            ? ctx.FindClassType(GenericNameOf(spec->parent->name))
            : nullptr;
    if (base == nullptr) return;
    spec->parent = BaseUnderOwnParams(spec, base, ctx, arena);
    return;
  }
  const DataType* actual = BaseActual(decl, actuals);
  if (actual == nullptr || actual->kind != DataTypeKind::kNamed) return;
  if (ClassTypeInfo* base = ctx.FindClassType(actual->type_name))
    spec->parent = base;
}

std::vector<DataType> SpelledActuals(const ClassDecl* decl,
                                     const std::vector<DataType>& actuals) {
  std::vector<DataType> spelled = actuals;
  for (size_t j = 0; j < spelled.size(); ++j) {
    DataType& actual = spelled[j];
    std::string_view pname = actual.param_arg_name;
    if (pname.empty() && j < decl->params.size()) pname = decl->params[j].first;
    if (decl->type_param_names.count(pname) == 0) continue;
    if (actual.kind != DataTypeKind::kImplicit ||
        actual.type_ref_expr == nullptr) {
      continue;
    }
    DataType type = TypeSpelledBy(actual.type_ref_expr);
    type.param_arg_name = actual.param_arg_name;
    actual = type;
  }
  return spelled;
}

}  // namespace

static Expr* BoundLiteral(int64_t value, Arena& arena) {
  auto* literal = arena.Create<Expr>();
  literal->kind = ExprKind::kIntegerLiteral;
  literal->int_val = value < 0 ? 0 - static_cast<uint64_t>(value)
                               : static_cast<uint64_t>(value);
  literal->text = *arena.Create<std::string>(std::to_string(literal->int_val));
  if (value >= 0) return literal;
  auto* negated = arena.Create<Expr>();
  negated->kind = ExprKind::kUnary;
  negated->op = TokenKind::kMinus;
  negated->lhs = literal;
  return negated;
}

Expr* WrittenBound(Expr* bound, SimContext& ctx, Arena& arena) {
  if (bound == nullptr || bound->kind == ExprKind::kIntegerLiteral)
    return bound;
  const Logic4Vec kValue = EvalExpr(bound, ctx, arena);
  if (!kValue.IsKnown()) return bound;
  return BoundLiteral(SelectBoundValue(kValue), arena);
}

std::vector<DataType> WithWrittenBoundsFolded(
    const std::vector<DataType>& actuals, SimContext& ctx, Arena& arena) {
  std::vector<DataType> folded = actuals;
  for (DataType& actual : folded) {
    actual.packed_dim_left = WrittenBound(actual.packed_dim_left, ctx, arena);
    actual.packed_dim_right = WrittenBound(actual.packed_dim_right, ctx, arena);
    for (auto& [left, right] : actual.extra_packed_dims) {
      left = WrittenBound(left, ctx, arena);
      right = WrittenBound(right, ctx, arena);
    }
  }
  return folded;
}

static constexpr int kMaxTypeHops = 16;

static bool IsBareTypeName(const DataType& type) {
  return type.kind == DataTypeKind::kNamed && type.scope_name.empty() &&
         type.outer_scope_names.empty() && type.type_params.empty() &&
         type.packed_dim_left == nullptr && type.extra_packed_dims.empty();
}

static bool DeclaresTypeName(const ClassDecl& decl, std::string_view name) {
  if (decl.type_param_names.count(name) != 0) return true;
  return std::ranges::any_of(decl.members, [name](const ClassMember* m) {
    return m->kind == ClassMemberKind::kTypedef && m->name == name;
  });
}

static const DataType* TypeNamedInClass(std::string_view name,
                                        const ClassTypeInfo* cls, int depth);

static const DataType* ResolvedInClass(const DataType* type,
                                       const ClassTypeInfo* cls, int depth) {
  if (type == nullptr || depth > kMaxTypeHops || !IsBareTypeName(*type))
    return type;
  const DataType* found = TypeNamedInClass(type->type_name, cls, depth + 1);
  return found != nullptr ? found : type;
}

static const DataType* TypeParamTypeOf(const ClassTypeInfo* cls,
                                       std::string_view name, int depth) {
  const ClassDecl* decl = cls->decl;
  for (size_t i = 0; i < decl->params.size(); ++i) {
    if (decl->params[i].first != name) continue;
    const DataType* actual = cls->param_actuals != nullptr
                                 ? ActualForParam(*cls->param_actuals, i, name)
                                 : nullptr;
    if (actual != nullptr && actual->kind != DataTypeKind::kImplicit)
      return actual;
    break;
  }
  return ResolvedInClass(TypeParamActual(nullptr, decl, name), cls, depth);
}

static const DataType* TypedefTypeOf(const ClassTypeInfo* cls,
                                     std::string_view name, int depth) {
  for (const ClassMember* m : cls->decl->members) {
    if (m->kind != ClassMemberKind::kTypedef || m->name != name ||
        m->typedef_item == nullptr)
      continue;
    if (!m->typedef_item->unpacked_dims.empty() && depth != 0) return nullptr;
    return ResolvedInClass(&m->typedef_item->typedef_type, cls, depth);
  }
  return nullptr;
}

static const DataType* MemberTypeOf(const ClassTypeInfo* cls,
                                    std::string_view name, int depth) {
  return cls->decl->type_param_names.count(name) != 0
             ? TypeParamTypeOf(cls, name, depth)
             : TypedefTypeOf(cls, name, depth);
}

static const DataType* TypeNamedInClass(std::string_view name,
                                        const ClassTypeInfo* cls, int depth) {
  for (const ClassTypeInfo* scope = cls; scope != nullptr;
       scope = scope->enclosing) {
    for (const ClassTypeInfo* c = scope; c != nullptr; c = c->parent) {
      if (c->decl == nullptr || !DeclaresTypeName(*c->decl, name)) continue;
      return MemberTypeOf(c, name, depth);
    }
  }
  return nullptr;
}

const DataType* EnclosingTypeActual(const ClassTypeInfo* cls,
                                    std::string_view name) {
  if (cls == nullptr || cls->enclosing == nullptr) return nullptr;
  for (const ClassTypeInfo* c = cls; c != nullptr; c = c->parent) {
    if (c->decl != nullptr && DeclaresTypeName(*c->decl, name)) return nullptr;
  }
  return TypeNamedInClass(name, cls->enclosing, 0);
}

const DataType* RunningClassTypedefType(std::string_view name,
                                        SimContext& ctx) {
  return TypeNamedInClass(name, ctx.CurrentMethodClass(), 0);
}

const DataType* RunningClassScalarType(const DataType& type, SimContext& ctx) {
  if (!IsBareTypeName(type)) return nullptr;
  const DataType* own = RunningClassTypedefType(type.type_name, ctx);
  if (own == nullptr) return nullptr;
  switch (own->kind) {
    case DataTypeKind::kNamed:
    case DataTypeKind::kStruct:
    case DataTypeKind::kUnion:
    case DataTypeKind::kEnum:
    case DataTypeKind::kImplicit:
      return nullptr;
    default:
      return own;
  }
}

const DataType* RunningTypeActual(std::string_view name, SimContext& ctx) {
  const ClassTypeInfo* running = ctx.CurrentMethodClass();
  if (const DataType* outer = EnclosingTypeActual(running, name)) return outer;
  if (running == nullptr || running->decl == nullptr ||
      running->decl->type_param_names.count(name) == 0) {
    return nullptr;
  }
  if (const DataType* bound = ctx.FindScopeTypeActual(name)) return bound;
  if (const DataType* actual = HolderActualFor(running, name)) return actual;
  const ClassObject* self = ctx.CurrentThis();
  bool own = self != nullptr && self->type != nullptr &&
             self->type->decl == running->decl;
  return TypeParamActual(own ? self : nullptr, running->decl, name);
}

namespace {

DataType RunningOperandType(const Expr& operand, SimContext& ctx) {
  DataType type;
  AdoptLogicVector(type,
                   {SimSelfWidth(&operand, ctx), SimSelfSigned(&operand, ctx)},
                   ctx.GetArena());
  if (!SimSelf4State(&operand, ctx)) type.kind = DataTypeKind::kBit;
  if (SimSelfReal(&operand, ctx)) type = TypeNameToDataType("real");
  return type;
}

void TypeRunningOperands(std::vector<DataType>& actuals, SimContext& ctx) {
  for (DataType& actual : actuals) {
    const Expr* ref = actual.type_ref_expr;
    if (ref == nullptr || ref->kind != ExprKind::kTypeRef ||
        ref->type_value != nullptr || ref->lhs == nullptr ||
        SimSelfWidth(ref->lhs, ctx) == 0) {
      continue;
    }
    std::string_view arg = actual.param_arg_name;
    actual = RunningOperandType(*ref->lhs, ctx);
    actual.param_arg_name = arg;
  }
}

std::vector<DataType> ActualsUnderRunningClass(const ClassDecl* decl,
                                               std::vector<DataType> written,
                                               SimContext& ctx) {
  TypeRunningOperands(written, ctx);
  std::vector<DataType> bound = SpelledActuals(decl, written);
  for (DataType& actual : bound) {
    if (actual.kind != DataTypeKind::kNamed) continue;
    const DataType* a = RunningTypeActual(actual.type_name, ctx);
    if (a == nullptr) continue;
    std::string_view arg = actual.param_arg_name;
    actual = *a;
    actual.param_arg_name = arg;
  }
  return bound;
}

}  // namespace

std::vector<DataType> ActualsUnderSpecialization(
    const ClassTypeInfo* holder, const std::vector<DataType>& written,
    SimContext& ctx) {
  std::vector<DataType> bound = written;
  for (DataType& actual : bound) {
    if (actual.kind != DataTypeKind::kNamed) continue;
    if (holder->decl->type_param_names.count(actual.type_name) == 0) {
      if (const ClassTypeInfo* cls = HolderScopeClass(holder, actual, ctx))
        actual.type_name = cls->name;
      else
        QualifyHolderTypedef(holder, actual);
      continue;
    }
    const DataType* a = HolderActualFor(holder, actual.type_name);
    if (a == nullptr && holder->param_actuals == nullptr)
      a = TypeParamActual(nullptr, holder->decl, actual.type_name);
    if (a == nullptr) continue;
    std::string_view arg = actual.param_arg_name;
    actual = *a;
    actual.param_arg_name = arg;
  }
  return bound;
}

ClassTypeInfo* ClassNamedByTypeParam(std::string_view name, SimContext& ctx,
                                     Arena& arena) {
  const DataType* actual = RunningTypeActual(name, ctx);
  if (actual == nullptr || actual->kind != DataTypeKind::kNamed) return nullptr;
  ClassTypeInfo* generic = nullptr;
  if (!actual->scope_name.empty()) {
    generic = ctx.FindClassType(std::string(actual->scope_name) +
                                "::" + std::string(actual->type_name));
  }
  if (generic == nullptr) generic = ctx.FindClassType(actual->type_name);
  if (generic == nullptr) return nullptr;
  return SpecializationOf(generic, actual->type_params, ctx, arena);
}

namespace {

using ParamValues = std::vector<std::pair<std::string_view, Logic4Vec>>;

struct WrittenActuals {
  const std::vector<DataType>* spelled = nullptr;
  const std::vector<DataType>* sized = nullptr;
};

struct EarlierParams {
  const ClassTypeInfo* generic = nullptr;
  const ParamValues* values = nullptr;
};

Logic4Vec DefaultUnderEarlierValues(ClassParamSizer& sizer, size_t i,
                                    EarlierParams earlier, SimContext& ctx,
                                    Arena& arena) {
  const ClassTypeInfo* generic = earlier.generic;
  const ClassDecl* decl = generic->decl;
  ctx.PushScope();
  for (const auto& [kName, kValue] : *earlier.values) {
    Variable* local = ctx.CreateLocalVariable(kName, kValue.width);
    local->value = kValue;
    for (size_t j = 0; j < decl->params.size(); ++j) {
      if (decl->params[j].first == kName)
        ShapeClassParamLocal(decl, j, local, ctx, arena);
    }
  }
  for (const auto& [kName, kDefault] : decl->params) {
    if (const DataType* type = sizer.TypeParamType(kName))
      ctx.BindScopeTypeActual(kName, type);
  }
  EnterClassDeclaration(*generic, ctx);
  ctx.PushMethodClass(generic);
  Logic4Vec value = sizer.Value(i, decl->params[i].second, ctx, arena);
  ctx.PopMethodClass();
  ctx.PopScope();
  return value;
}

std::string SpecializationKey(const ClassTypeInfo* generic,
                              const WrittenActuals& written, SimContext& ctx,
                              Arena& arena, ParamValues& values) {
  const ClassDecl* decl = generic->decl;
  const std::vector<DataType>& spelled = *written.spelled;
  ClassParamSizer sizer(decl);
  sizer.UseTypeActuals(written.sized);
  std::string key(generic->name);
  key += "#(";
  for (size_t i = 0; i < decl->params.size(); ++i) {
    if (i != 0) key += ',';
    std::string_view pname = decl->params[i].first;
    const DataType* actual = ActualForParam(spelled, i, pname);
    if (decl->type_param_names.count(pname) != 0) {
      key += TypeActualKey(decl, i, actual, ctx);
      continue;
    }
    const bool kWritten = actual != nullptr && actual->type_ref_expr != nullptr;
    Logic4Vec value =
        kWritten ? sizer.Value(i, actual->type_ref_expr, ctx, arena)
        : decl->params[i].second != nullptr
            ? DefaultUnderEarlierValues(
                  sizer, i, {.generic = generic, .values = &values}, ctx, arena)
            : MakeLogic4VecVal(arena, 32, 0);
    key += std::to_string(value.ToUint64());
    values.emplace_back(pname, value);
  }
  key += ')';
  return key;
}

void OwnVTableEntries(ClassTypeInfo* spec) {
  for (VTableEntry& entry : spec->vtable) {
    if (entry.owner == nullptr) continue;
    for (const ClassTypeInfo* level = spec; level != nullptr;
         level = level->parent) {
      if (level->decl == entry.owner->decl) {
        entry.owner = level;
        break;
      }
    }
  }
}

const DataType* TypeParamActualIn(const ClassDecl* decl,
                                  const std::vector<DataType>& actuals,
                                  std::string_view name) {
  for (size_t i = 0; i < decl->params.size(); ++i) {
    if (decl->params[i].first == name) return ActualForParam(actuals, i, name);
  }
  return nullptr;
}

const DataType* IntegralElementOf(const DataType* actual, SimContext& ctx) {
  if (actual == nullptr) return nullptr;
  const DataType* element = actual;
  if (actual->kind == DataTypeKind::kNamed) {
    const ModuleItem* item = ctx.FindTypedefItem(actual->type_name);
    if (item != nullptr && !item->unpacked_dims.empty())
      element = &item->typedef_type;
  }
  if (DeclaredTypeIsString(*element, ctx) || DeclaredTypeIsReal(*element, ctx))
    return nullptr;
  return element;
}

std::string_view ActualLayoutKey(const ClassTypeInfo& spec,
                                 std::string_view param, const DataType& actual,
                                 SimContext& ctx) {
  if (actual.packed_dim_left != nullptr) return {};
  const bool kInPlace = !actual.struct_members.empty();
  auto* key = ctx.GetArena().Create<std::string>(
      kInPlace ? std::string(spec.name) + "::" + std::string(param)
               : TypeChainKey(actual));
  if (kInPlace) RegisterTypeLayout(*key, &actual, ctx, ctx.GetArena());
  return ctx.FindStructType(*key) != nullptr ? std::string_view(*key)
                                             : std::string_view{};
}

const ClassMember* DeclaredProperty(const ClassDecl* decl,
                                    std::string_view name) {
  for (const auto* m : decl->members) {
    if (m->kind == ClassMemberKind::kProperty && !m->is_param &&
        m->name == name)
      return m;
  }
  return nullptr;
}

void UnsizeTypeParamProperty(ClassTypeInfo::PropertyInfo& prop,
                             const ClassMember& member) {
  prop.width = 32;
  prop.width_is_declared = false;
  prop.is_4state = Is4stateType(member.data_type, {});
  prop.is_signed = IsSignedType(member.data_type, {});
  prop.type_name = member.data_type.type_name;
}

}  // namespace

std::string_view PropertyTypeParam(const ClassDecl* decl,
                                   std::string_view property) {
  const ClassMember* member = DeclaredProperty(decl, property);
  if (member == nullptr) return {};
  const DataType& type = member->data_type;
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty() ||
      type.packed_dim_left != nullptr)
    return {};
  return TypeParamNamedBy(decl, type.type_name);
}

bool SizeFromTypeParamType(ClassTypeInfo::PropertyInfo& prop,
                           const DataType& type, const ScopeMap& scope,
                           SimContext& ctx) {
  const DataType* element = IntegralElementOf(&type, ctx);
  if (element == nullptr) return false;
  uint32_t width =
      IsIntegralType(element->kind) ? PackedDimProduct(*element, scope) : 0;
  if (width == 0) width = DeclaredTypeWidth(*element, ctx);
  if (width == 0) return false;
  prop.width = width;
  prop.width_is_declared = true;
  prop.is_signed = DeclaredTypeIsSigned(*element, ctx);
  prop.is_4state = DeclaredTypeIs4State(*element, ctx);
  return true;
}

bool TypeParamPropertyAs(ClassTypeInfo::PropertyInfo& prop,
                         const ClassDecl* decl, const DataType& type,
                         const ScopeMap& scope, SimContext& ctx) {
  if (SizeFromTypeParamType(prop, type, scope, ctx)) return true;
  UnsizeTypeParamProperty(prop, *DeclaredProperty(decl, prop.name));
  return false;
}

void SizeDefaultTypeParamProperties(ClassTypeInfo* info,
                                    const std::vector<DataType>& actuals,
                                    const ScopeMap& scope, SimContext& ctx) {
  const ClassDecl* decl = info->decl;
  for (auto& prop : info->properties) {
    std::string_view pname = PropertyTypeParam(decl, prop.name);
    if (pname.empty() || TypeParamActualIn(decl, actuals, pname) != nullptr)
      continue;
    const DataType* fallback = TypeParamActual(nullptr, decl, pname);
    if (fallback->kind == DataTypeKind::kImplicit) continue;
    if (!SizeFromTypeParamType(prop, *fallback, scope, ctx)) continue;
    std::string_view layout = ActualLayoutKey(*info, pname, *fallback, ctx);
    if (!layout.empty()) prop.type_name = layout;
  }
}

namespace {

void SizeTypeParamProperties(ClassTypeInfo* spec,
                             const std::vector<DataType>& actuals,
                             SimContext& ctx) {
  const ClassDecl* decl = spec->decl;
  for (auto& prop : spec->properties) {
    std::string_view pname = PropertyTypeParam(decl, prop.name);
    const DataType* written =
        pname.empty() ? nullptr : TypeParamActualIn(decl, actuals, pname);
    if (written == nullptr ||
        !TypeParamPropertyAs(prop, decl, *written, {}, ctx))
      continue;
    std::string_view layout = ActualLayoutKey(*spec, pname, *written, ctx);
    if (!layout.empty()) prop.type_name = layout;
  }
}

ScopeMap SpecializationParamScope(const ClassTypeInfo* spec,
                                  const ParamValues& values) {
  ScopeMap scope;
  if (spec->unit_constants != nullptr) scope = *spec->unit_constants;
  for (const auto& [kPname, kValue] : values)
    scope[kPname] = SelectBoundValue(kValue);
  for (const auto* member : spec->decl->members) {
    if (member->kind != ClassMemberKind::kProperty || !member->is_param ||
        member->init_expr == nullptr) {
      continue;
    }
    if (auto v = ConstEvalInt(member->init_expr, scope))
      scope[member->name] = *v;
  }
  return scope;
}

bool SizeClassTypedefProperty(ClassTypeInfo::PropertyInfo& prop,
                              const DataType& type, const ClassTypeInfo* spec,
                              const ScopeMap& scope, SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty())
    return false;
  if (ClassAggregateTypedef(*spec->decl, type.type_name) == nullptr)
    return false;
  std::string_view key = RegisterSpecializationTypedefLayout(
      spec->name, *spec, type.type_name, scope, ctx);
  if (const StructTypeInfo* layout = ctx.FindStructType(key)) {
    prop.type_name = key;
    prop.width = layout->total_width;
    prop.width_is_declared = true;
  }
  return true;
}

bool SizeInPlaceProperty(ClassTypeInfo::PropertyInfo& prop,
                         const ClassMember& member, const ClassTypeInfo* spec,
                         const ScopeMap& scope, SimContext& ctx) {
  const DataType& type = member.data_type;
  if ((type.kind != DataTypeKind::kStruct &&
       type.kind != DataTypeKind::kUnion) ||
      type.packed_dim_left != nullptr)
    return false;
  std::string_view key = RegisterSpecializationInPlaceLayout(
      spec->name, *spec, member, scope, ctx);
  prop.type_name = key;
  prop.width = ctx.FindStructType(key)->total_width;
  prop.width_is_declared = true;
  return true;
}

std::string_view BaseTypedefKey(const DataType& type, const ClassTypeInfo& spec,
                                SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty()) return {};
  const ClassDecl* decl = nullptr;
  const ClassTypeInfo* owner =
      ClassTypedefDeclarer(type.type_name, spec, *spec.decl, decl);
  if (owner == nullptr || owner == &spec || !ClassHasValueParams(*decl))
    return {};
  if (ClassAggregateTypedef(*decl, type.type_name) == nullptr) return {};
  return ClassTypedefLayoutKey(*owner, type.type_name, ctx);
}

void SizeBaseTypedefProperties(ClassTypeInfo* spec, SimContext& ctx) {
  for (auto& prop : spec->properties) {
    const ClassMember* member = DeclaredProperty(spec->decl, prop.name);
    if (member == nullptr) continue;
    std::string_view key = BaseTypedefKey(member->data_type, *spec, ctx);
    const StructTypeInfo* layout =
        key.empty() ? nullptr : ctx.FindStructType(key);
    if (layout == nullptr) continue;
    prop.type_name = key;
    prop.width = layout->total_width;
    prop.width_is_declared = true;
  }
}

uint32_t SpecializationTypeWidth(const DataType& type,
                                 const ClassTypeInfo* spec, SimContext& ctx) {
  if (type.kind == DataTypeKind::kNamed) return DeclaredTypeWidth(type, ctx);
  ctx.PushMethodClass(spec);
  uint32_t width = DeclaredTypeWidth(type, ctx);
  ctx.PopMethodClass();
  return width;
}

void SizeValueParamProperties(ClassTypeInfo* spec, const ParamValues& values,
                              const std::vector<DataType>& actuals,
                              SimContext& ctx, Arena& arena) {
  if (values.empty() && actuals.empty()) return;
  ScopeMap scope = SpecializationParamScope(spec, values);
  TypedefMap type_params = TypeParamTypes(spec->decl, actuals, ctx);
  TypedefRegistryGuard type_param_guard(&type_params, nullptr);
  const TypedefMap kNamedTypes = ClassNamedTypes(spec->decl, type_params, ctx);
  for (auto& prop : spec->properties) {
    const ClassMember* member = DeclaredProperty(spec->decl, prop.name);
    if (member == nullptr) continue;
    const DataType& type = *TypeOfThisNamed(&member->data_type, spec, ctx);
    if (SizeInPlaceProperty(prop, *member, spec, scope, ctx) ||
        SizeClassTypedefProperty(prop, type, spec, scope, ctx))
      continue;
    uint32_t width = ClassScopedTypeWidth(type, kNamedTypes, scope);
    if (width == 0)
      width = SpecializationTypeWidth(
          ClassPropertyType(type, spec->decl, type_params), spec, ctx);
    if (width == 0) continue;
    prop.width = width;
    prop.width_is_declared = true;
    if (TypeParamNamedBy(spec->decl, type.type_name).empty()) continue;
    prop.is_4state = ClassPropertyIs4State(type, kNamedTypes, ctx);
    prop.is_signed = ClassPropertyIsSigned(type, kNamedTypes, ctx);
  }
  ShapeArrayProperties(spec, spec->decl, scope, ctx, arena);
}

}  // namespace

static std::optional<int64_t> RunningScopeSize(const Expr* dim, SimContext& ctx,
                                               Arena& arena) {
  bool readable = dim->kind == ExprKind::kIdentifier
                      ? ctx.FindVariable(dim->text) != nullptr
                      : dim->kind == ExprKind::kBinary;
  if (!readable) return std::nullopt;
  Logic4Vec value = EvalExpr(dim, ctx, arena);
  if (!value.IsKnown()) return std::nullopt;
  return static_cast<int64_t>(value.ToUint64());
}

PropertyArrayDim FoldPropertyDimension(const Expr* dim, const ScopeMap& scope,
                                       SimContext& ctx, Arena& arena) {
  if (dim == nullptr) return {};
  if (dim->kind != ExprKind::kBinary || dim->op != TokenKind::kColon ||
      dim->lhs == nullptr || dim->rhs == nullptr) {
    std::optional<int64_t> size = ConstEvalInt(dim, scope);
    if (!size) size = RunningScopeSize(dim, ctx, arena);
    if (!size || *size <= 0) return {};
    return {static_cast<uint32_t>(*size), 0, false};
  }
  auto bound = [&](const Expr* e) {
    if (auto v = ConstEvalInt(e, scope)) return *v;
    return static_cast<int64_t>(EvalExpr(e, ctx, arena).ToUint64());
  };
  int64_t left = bound(dim->lhs);
  int64_t right = bound(dim->rhs);
  if (left < right) {
    return {static_cast<uint32_t>(right - left + 1), left, false};
  }
  return {static_cast<uint32_t>(left - right + 1), right, left > right};
}

static void TakeParamArrayActuals(ClassTypeInfo* spec,
                                  const std::vector<DataType>& spelled) {
  const ClassDecl* decl = spec->decl;
  for (size_t i = 0; i < decl->params.size(); ++i) {
    std::string_view pname = decl->params[i].first;
    if (decl->param_port_unpacked_dims.count(pname) == 0) continue;
    const DataType* actual = ActualForParam(spelled, i, pname);
    if (actual == nullptr) continue;
    for (auto& prop : spec->properties) {
      if (prop.name == pname) prop.init_expr = actual->type_ref_expr;
    }
  }
}

namespace {

struct MadeActuals {
  const std::vector<DataType>* spelled = nullptr;
  const std::vector<DataType>* sized = nullptr;
  const ParamValues* values = nullptr;
};

}  // namespace

static ClassTypeInfo* MakeSpecialization(ClassTypeInfo* generic,
                                         std::string key,
                                         const MadeActuals& made,
                                         SimContext& ctx, Arena& arena) {
  const std::vector<DataType>& spelled = *made.spelled;
  const ParamValues& values = *made.values;
  auto* spec = arena.Create<ClassTypeInfo>(*generic);
  spec->name = *arena.Create<std::string>(std::move(key));
  spec->param_actuals = arena.Create<std::vector<DataType>>(spelled);
  SizeTypeParamProperties(spec, spelled, ctx);
  for (auto& [kPname, kValue] : values)
    spec->static_properties[std::string(kPname)] = kValue;
  SizeValueParamProperties(spec, values, spelled, ctx, arena);
  SizeDefaultTypeParamProperties(spec, spelled,
                                 SpecializationParamScope(spec, values), ctx);
  CollectClassEnumMembers(spec, spec->decl,
                          SpecializationParamScope(spec, values), ctx, arena);
  TakeParamArrayActuals(spec, spelled);
  BindSpecializationBase(spec, spelled, ctx, arena);
  SizeBaseTypedefProperties(spec, ctx);
  OwnVTableEntries(spec);
  ClassParamSizer body_sizer(generic->decl, generic->name);
  body_sizer.UseTypeActuals(arena.Create<std::vector<DataType>>(*made.sized));
  ClassParamStorage storage = ClassStaticStorage(spec);
  storage.declared_by = spec;
  ctx.PushMethodClass(spec);
  FoldClassBodyParams(body_sizer, storage, ctx, arena);
  ctx.PopMethodClass();
  ctx.RegisterClassType(spec->name, spec);
  RegisterClassScopeTypedefAliases(spec, ctx, arena);
  LowerNestedClassesUnder(spec, ctx, arena);
  InitSpecializationStaticProperties(spec, ctx, arena);
  return spec;
}

ClassTypeInfo* SpecializationOf(ClassTypeInfo* generic,
                                const std::vector<DataType>& actuals,
                                SimContext& ctx, Arena& arena) {
  if (generic == nullptr || generic->decl == nullptr || actuals.empty())
    return generic;
  std::vector<DataType> spelled = SpelledActuals(generic->decl, actuals);
  const std::vector<DataType> kFolded =
      WithWrittenBoundsFolded(TypesOfTheReader(spelled, ctx), ctx, arena);
  ParamValues values;
  std::string key = SpecializationKey(
      generic, {.spelled = &spelled, .sized = &kFolded}, ctx, arena, values);
  ParamValues default_values;
  const std::vector<DataType> kNone;
  if (key == SpecializationKey(generic, {.spelled = &kNone, .sized = &kNone},
                               ctx, arena, default_values))
    return generic;
  const std::string kOuter =
      ctx.SetClassInstanceScope(std::string(generic->instance_scope));
  ClassTypeInfo* spec = generic->instance_scope.empty()
                            ? ctx.FindClassType(key)
                            : ctx.ExactClassType(key);
  if (spec == nullptr) {
    spec = MakeSpecialization(
        generic, std::move(key),
        {.spelled = &spelled, .sized = &kFolded, .values = &values}, ctx,
        arena);
  }
  ctx.SetClassInstanceScope(kOuter);
  return spec;
}

ClassTypeInfo* OperandTypedSpecializationOf(ClassTypeInfo* generic,
                                            std::vector<DataType> actuals,
                                            SimContext& ctx) {
  TypeRunningOperands(actuals, ctx);
  return SpecializationOf(generic, actuals, ctx, ctx.GetArena());
}

void BindDeclarationBase(ClassTypeInfo* info, SimContext& ctx, Arena& arena) {
  const ClassDecl* decl = info->decl;
  if (decl == nullptr || info->parent == nullptr ||
      decl->base_class_type_params.empty() ||
      decl->type_param_names.count(decl->base_class) != 0) {
    return;
  }
  ClassTypeInfo* base = ctx.FindClassType(info->parent->name);
  if (base == nullptr) return;
  ClassTypeInfo* spec = BaseUnderOwnParams(info, base, ctx, arena);
  if (spec == nullptr || spec == base) return;
  info->parent = spec;
  OwnVTableEntries(info);
  SizeBaseTypedefProperties(info, ctx);
}

static const std::vector<DataType>* ActualsAlong(const DataType& type,
                                                 std::string_view name,
                                                 std::string_view scope) {
  for (const DataType& written : type.specialized_scopes) {
    if (written.type_name == name && written.scope_name == scope)
      return &written.type_params;
  }
  return nullptr;
}

static ClassTypeInfo* FirstScopeClass(std::string_view name,
                                      std::string_view package,
                                      SimContext& ctx) {
  if (!package.empty()) {
    if (ClassTypeInfo* in_package =
            ctx.FindClassType(std::string(package) + "::" + std::string(name)))
      return in_package;
  }
  return ctx.FindClassType(name);
}

ClassTypeInfo* NestedClassAlongScopes(const DataType& type, SimContext& ctx,
                                      Arena& arena, std::string_view package) {
  if (type.specialized_scopes.empty() && type.outer_scope_names.empty())
    return nullptr;
  return ClassAlongScopes(type, ctx, arena, package);
}

static ClassTypeInfo* ScopeClassNamed(const ClassTypeInfo* cls,
                                      std::string& prefix,
                                      std::string_view name,
                                      std::string_view package,
                                      SimContext& ctx) {
  std::string key = cls != nullptr ? std::string(cls->name) : prefix;
  if (!key.empty()) key += "::";
  key += name;
  ClassTypeInfo* found = cls == nullptr && prefix.empty()
                             ? FirstScopeClass(name, package, ctx)
                             : ctx.FindClassType(key);
  if (found == nullptr && cls == nullptr) prefix = std::move(key);
  return found;
}

ClassTypeInfo* ClassAlongScopes(const DataType& type, SimContext& ctx,
                                Arena& arena, std::string_view package) {
  std::vector<std::string_view> chain(type.outer_scope_names);
  chain.push_back(type.scope_name);
  if (chain.front() == "$unit") chain.erase(chain.begin());
  ClassTypeInfo* cls = nullptr;
  std::string prefix;
  std::string_view scope;
  for (std::string_view name : chain) {
    ClassTypeInfo* found = ScopeClassNamed(cls, prefix, name, package, ctx);
    if (found == nullptr && cls != nullptr) return nullptr;
    if (found != nullptr) {
      const std::vector<DataType>* actuals = ActualsAlong(type, name, scope);
      cls = actuals != nullptr ? SpecializationOf(found, *actuals, ctx, arena)
                               : found;
    }
    scope = name;
  }
  if (cls == nullptr) return nullptr;
  return ctx.FindClassType(std::string(cls->name) +
                           "::" + std::string(type.type_name));
}

const std::vector<DataType>& OwnClassActuals(const DataType& type) {
  static const std::vector<DataType> kNone;
  return !type.specialized_scopes.empty() && !type.param_assignment_written
             ? kNone
             : type.type_params;
}

static ClassTypeInfo* NestedUnderSpecializedPrefix(const Expr* base,
                                                   SimContext& ctx,
                                                   Arena& arena) {
  if (base->kind != ExprKind::kMemberAccess || !base->is_scope_resolution)
    return nullptr;
  ClassTypeInfo* outer = ScopeNamedSpecialization(base->lhs, ctx, arena);
  if (outer == nullptr) return nullptr;
  ClassTypeInfo* nested = ctx.FindClassType(
      std::string(outer->name) + "::" + std::string(base->rhs->text));
  if (nested == nullptr || !base->has_param_spec || base->elements.empty())
    return nested;
  return SpecializationOf(
      nested, ActualsUnderRunningClass(nested->decl, ScopeActuals(*base), ctx),
      ctx, arena);
}

ClassTypeInfo* ScopeNamedSpecialization(const Expr* base, SimContext& ctx,
                                        Arena& arena) {
  if (ClassTypeInfo* nested = NestedUnderSpecializedPrefix(base, ctx, arena))
    return nested;
  ClassTypeInfo* generic = ctx.FindClassType(ScopedClassKey(base, arena));
  if (generic == nullptr || generic->decl == nullptr) return nullptr;
  if (base->has_param_spec && !base->elements.empty()) {
    return SpecializationOf(
        generic,
        ActualsUnderRunningClass(generic->decl, ScopeActuals(*base), ctx), ctx,
        arena);
  }
  const ClassTypeInfo* running = ctx.CurrentMethodClass();
  if (running == nullptr || running->decl != generic->decl) return nullptr;
  return ctx.FindClassType(running->name);
}

bool TryScopeSpecializationStaticMember(const Expr* expr, SimContext& ctx,
                                        Arena& arena, Logic4Vec& out) {
  if (expr == nullptr || expr->rhs == nullptr ||
      expr->rhs->kind != ExprKind::kIdentifier) {
    return false;
  }
  const ClassTypeInfo* spec = ScopeNamedSpecialization(expr->lhs, ctx, arena);
  if (spec == nullptr) return false;
  const ClassTypeInfo* declarer = spec->StaticPropertyDeclarer(expr->rhs->text);
  if (declarer == nullptr)
    return TryClassScopeEnumLiteral(expr->rhs->text, spec, arena, out);
  out = declarer->static_properties.find(std::string(expr->rhs->text))->second;
  return true;
}

}  // namespace delta
