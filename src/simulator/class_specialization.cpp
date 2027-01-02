#include "simulator/class_specialization.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/queue_dim.h"
#include "elaborator/scope_value_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_constants.h"
#include "simulator/class_enum_members.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization_key.h"
#include "simulator/class_type_aliases.h"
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
    actuals[i].param_arg_name = base.arg_names[i];
  }
  return actuals;
}

const DataType* TypeParamActualIn(const ClassDecl* decl,
                                  const std::vector<DataType>& actuals,
                                  std::string_view name) {
  const auto kAt = std::ranges::find(
      decl->params, name, &std::pair<std::string_view, Expr*>::first);
  return ActualForParam(actuals,
                        static_cast<size_t>(kAt - decl->params.begin()), name);
}

const DataType* HolderActualFor(const ClassTypeInfo* holder,
                                std::string_view pname) {
  if (holder->param_actuals == nullptr) return nullptr;
  return TypeParamActualIn(holder->decl, *holder->param_actuals, pname);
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
    const Logic4Vec& value = info->static_properties.at(std::string(pname));
    CreateClassParamLocal(*decl, i, value, ctx);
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
  if (!decl->base_class_type_params.empty()) {
    if (spec->parent != nullptr) {
      spec->parent =
          BaseUnderOwnParams(spec, spec->parent->generic, ctx, arena);
    }
    return;
  }
  if (decl->type_param_names.count(decl->base_class) == 0) return;
  const DataType* actual = TypeParamActualIn(decl, actuals, decl->base_class);
  if (actual == nullptr) return;
  spec->parent =
      SpecializationOf(ctx.FindClassType(DeclaredClassKey(*actual, ctx, arena)),
                       OwnClassActuals(*actual), ctx, arena);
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

template <typename Declared>
static void FoldPackedBounds(Declared& declared, const BoundReader& read) {
  declared.packed_dim_left = read(declared.packed_dim_left);
  declared.packed_dim_right = read(declared.packed_dim_right);
  for (auto& [left, right] : declared.extra_packed_dims) {
    left = read(left);
    right = read(right);
  }
}

static Expr* WrittenDim(Expr* dim, const BoundReader& read, Arena& arena) {
  if (dim == nullptr) return nullptr;
  const bool kIsRange =
      dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon;
  if (kIsRange || IsQueueDim(dim)) {
    auto* written = arena.Create<Expr>(*dim);
    written->lhs = read(dim->lhs);
    written->rhs = read(dim->rhs);
    return written;
  }
  const bool kIsName = TypeSpelledBy(dim).kind != DataTypeKind::kImplicit;
  return kIsName ? dim : read(dim);
}

static void FoldWrittenBounds(DataType& type, const BoundReader& read,
                              Arena& arena) {
  FoldPackedBounds(type, read);
  for (StructMember& member : type.struct_members) {
    FoldPackedBounds(member, read);
    for (Expr*& dim : member.unpacked_dims) dim = WrittenDim(dim, read, arena);
    if (member.nested_type == nullptr) continue;
    auto* nested = arena.Create<DataType>(*member.nested_type);
    FoldWrittenBounds(*nested, read, arena);
    member.nested_type = nested;
  }
}

static std::vector<DataType> WithBoundsRead(
    const std::vector<DataType>& actuals, const BoundReader& read,
    Arena& arena) {
  std::vector<DataType> folded = actuals;
  for (DataType& actual : folded) FoldWrittenBounds(actual, read, arena);
  return folded;
}

std::vector<DataType> WithWrittenBoundsFolded(
    const std::vector<DataType>& actuals, SimContext& ctx, Arena& arena) {
  return WithBoundsRead(
      actuals, [&](Expr* bound) { return WrittenBound(bound, ctx, arena); },
      arena);
}

bool IsBareTypeName(const DataType& type) {
  return type.kind == DataTypeKind::kNamed && type.scope_name.empty() &&
         type.type_params.empty() && type.packed_dim_left == nullptr;
}

static bool DeclaresTypeName(const ClassDecl& decl, std::string_view name) {
  if (decl.type_param_names.count(name) != 0) return true;
  return std::ranges::any_of(decl.members, [name](const ClassMember* m) {
    return m->kind == ClassMemberKind::kTypedef && m->name == name;
  });
}

struct TypeInClass {
  const DataType* type = nullptr;
  const ClassTypeInfo* cls = nullptr;
  bool is_array = false;
};

static TypeInClass TypeParamIn(const ClassTypeInfo* cls,
                               std::string_view name) {
  const ClassDecl* decl = cls->decl;
  if (cls->param_actuals != nullptr) {
    const DataType* actual = TypeParamActualIn(decl, *cls->param_actuals, name);
    if (actual != nullptr && actual->kind != DataTypeKind::kImplicit)
      return {.type = actual, .cls = nullptr, .is_array = false};
  }
  return {.type = TypeParamActual(nullptr, decl, name),
          .cls = cls,
          .is_array = false};
}

static TypeInClass TypedefIn(const ClassTypeInfo* cls, std::string_view name) {
  const auto kMember =
      std::ranges::find_if(cls->decl->members, [name](const ClassMember* m) {
        return m->kind == ClassMemberKind::kTypedef && m->name == name;
      });
  const ModuleItem& item = *(*kMember)->typedef_item;
  return {.type = &item.typedef_type,
          .cls = cls,
          .is_array = !item.unpacked_dims.empty()};
}

static TypeInClass DeclaredInClass(std::string_view name,
                                   const ClassTypeInfo* cls) {
  for (const ClassTypeInfo* scope = cls; scope != nullptr;
       scope = scope->enclosing) {
    for (const ClassTypeInfo* c = scope; c != nullptr; c = c->parent) {
      if (!DeclaresTypeName(*c->decl, name)) continue;
      return c->decl->type_param_names.count(name) != 0 ? TypeParamIn(c, name)
                                                        : TypedefIn(c, name);
    }
  }
  return {};
}

static const DataType* FollowedInClass(const TypeInClass& first) {
  if (first.type == nullptr) return nullptr;
  const ClassTypeInfo* cls = first.cls;
  return ChainOfTypes(*first.type,
                      [&cls](const DataType& named) -> const DataType* {
                        if (!IsBareTypeName(named)) return nullptr;
                        const TypeInClass kNext =
                            DeclaredInClass(named.type_name, cls);
                        if (kNext.is_array) return nullptr;
                        cls = kNext.cls;
                        return kNext.type;
                      })
      .back();
}

static const DataType* TypeNamedInClass(std::string_view name,
                                        const ClassTypeInfo* cls) {
  return FollowedInClass(DeclaredInClass(name, cls));
}

const DataType* EnclosingTypeActual(const ClassTypeInfo* cls,
                                    std::string_view name) {
  if (cls == nullptr || cls->enclosing == nullptr) return nullptr;
  for (const ClassTypeInfo* c = cls; c != nullptr; c = c->parent) {
    if (DeclaresTypeName(*c->decl, name)) return nullptr;
  }
  return TypeNamedInClass(name, cls->enclosing);
}

const DataType* TypeParamOfSpecialization(const ClassTypeInfo& spec,
                                          std::string_view name) {
  return FollowedInClass(TypeParamIn(&spec, name));
}

const DataType* RunningClassTypedefType(std::string_view name,
                                        SimContext& ctx) {
  return TypeNamedInClass(name, ctx.CurrentMethodClass());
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
  if (running == nullptr || running->decl->type_param_names.count(name) == 0)
    return nullptr;
  if (const DataType* bound = ctx.FindScopeTypeActual(name)) return bound;
  if (const DataType* actual = HolderActualFor(running, name)) return actual;
  const ClassObject* self = ctx.CurrentThis();
  bool own = self != nullptr && self->type->decl == running->decl;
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

bool IsSizedWhereItRuns(const Expr* ref, SimContext& ctx) {
  if (ref == nullptr || ref->kind != ExprKind::kTypeRef) return false;
  if (ref->type_value != nullptr && !ref->sized_per_instance) return false;
  return SimSelfWidth(ref->lhs, ctx) != 0;
}

void TypeRunningOperands(std::vector<DataType>& actuals, SimContext& ctx) {
  for (DataType& actual : actuals) {
    const Expr* ref = actual.type_ref_expr;
    if (!IsSizedWhereItRuns(ref, ctx)) continue;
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
    if (a == nullptr) a = TypeParamOfSpecialization(*holder, actual.type_name);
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
    generic = ClassNamed(
        std::string(actual->scope_name) + "::" + std::string(actual->type_name),
        ctx, arena);
  }
  if (generic == nullptr) generic = ClassNamed(actual->type_name, ctx, arena);
  if (generic == nullptr) return nullptr;
  return SpecializationOf(generic, actual->type_params, ctx, arena);
}

namespace {

struct WrittenActuals {
  const std::vector<DataType>* spelled = nullptr;
  const std::vector<DataType>* sized = nullptr;
};

struct EarlierParams {
  const ClassTypeInfo* generic = nullptr;
  const ParamValues* values = nullptr;
  const std::vector<DataType>* spelled = nullptr;
};

Logic4Vec DefaultUnderEarlierValues(ClassParamSizer& sizer, size_t i,
                                    EarlierParams earlier, SimContext& ctx,
                                    Arena& arena) {
  const ClassTypeInfo* generic = earlier.generic;
  const ClassDecl* decl = generic->decl;
  const std::vector<EarlierHeaderArray> kArrays =
      HeaderArraysReadByDefault(*generic, i, *earlier.spelled, ctx, arena);
  ctx.PushScope();
  for (const auto& [kName, kValue] : *earlier.values) {
    if (decl->param_port_unpacked_dims.contains(kName)) continue;
    const auto kParam = std::ranges::find(
        decl->params, kName, &std::pair<std::string_view, Expr*>::first);
    CreateClassParamLocal(
        *decl, static_cast<size_t>(kParam - decl->params.begin()), kValue, ctx);
  }
  for (size_t j = 0; j < decl->params.size(); ++j) {
    if (decl->type_param_names.contains(decl->params[j].first))
      sizer.BindTypeParam(j, ctx);
  }
  for (const DataType& type : decl->param_types | std::views::take(i + 1))
    ForEachEnumTypeIn(type, sizer.BindingLabels(ctx));
  EnterClassDeclaration(*generic, ctx);
  ctx.PushMethodClass(generic);
  BindHeaderArrays(*generic, kArrays, ctx, arena);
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
    const Expr* written = OverrideExprOf(spelled, i, pname);
    Logic4Vec value =
        written != nullptr ? sizer.Value(i, written, ctx, arena)
        : decl->params[i].second != nullptr
            ? DefaultUnderEarlierValues(
                  sizer, i,
                  {.generic = generic, .values = &values, .spelled = &spelled},
                  ctx, arena)
            : MakeLogic4VecVal(arena, 32, 0);
    key += std::to_string(value.ToUint64());
    values.emplace_back(pname, value);
  }
  key += ')';
  return key;
}

const DataType* IntegralElementOf(const DataType* actual, SimContext& ctx) {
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
                                 const ScopeMap& scope, SimContext& ctx) {
  std::string_view key;
  if (actual.struct_members.empty()) {
    key = LayoutOfTypeArgument(
              actual, {.info = spec, .cls = *spec.decl, .params = scope}, ctx)
              .key;
  } else {
    key = *ctx.GetArena().Create<std::string>(std::string(spec.name) +
                                              "::" + std::string(param));
    RegisterTypeLayout(key, &actual, ctx, ctx.GetArena());
  }
  return ctx.FindStructType(key) != nullptr ? key : std::string_view{};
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
                             const ClassMember& member, const DataType& actual,
                             SimContext& ctx) {
  prop.width = WidthWhenUnsized(actual, ctx);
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
  prop.is_string = DeclaredTypeIsString(type, ctx);
  if (SizeFromTypeParamType(prop, type, scope, ctx)) return true;
  UnsizeTypeParamProperty(prop, *DeclaredProperty(decl, prop.name), type, ctx);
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
    std::string_view layout =
        ActualLayoutKey(*info, pname, *fallback, scope, ctx);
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
    std::string_view layout = ActualLayoutKey(*spec, pname, *written, {}, ctx);
    if (!layout.empty()) prop.type_name = layout;
  }
}

bool SizeTypedefProperty(ClassTypeInfo::PropertyInfo& prop,
                         const DataType& type, const ClassTypeInfo* spec,
                         const ScopeMap& scope, SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed ||
      !TypeParamNamedBy(spec->decl, type.type_name).empty())
    return false;
  const PropertyLayout kHeld = LayoutOfProperty(
      type, {.info = *spec, .cls = *spec->decl, .params = scope}, ctx);
  const StructTypeInfo* element = ctx.FindStructType(kHeld.key);
  if (element == nullptr) return false;
  prop.type_name = kHeld.key;
  prop.width = element->total_width * kHeld.count;
  prop.width_is_declared = true;
  return true;
}

bool SizeInPlaceProperty(ClassTypeInfo::PropertyInfo& prop,
                         const ClassMember& member, const ClassTypeInfo* spec,
                         const ScopeMap& scope, SimContext& ctx) {
  const DataType& type = member.data_type;
  if (!WritesAStructure(type)) return false;
  std::string_view key = RegisterSpecializationInPlaceLayout(
      spec->name, *spec, member, scope, ctx);
  prop.type_name = key;
  prop.width = ctx.FindStructType(key)->total_width *
               ElementsWrittenOn(type, scope, ctx);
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

void SizePropertiesUnder(ClassTypeInfo* spec, const ScopeMap& scope,
                         const std::vector<DataType>& actuals, SimContext& ctx,
                         Arena& arena) {
  TypedefMap type_params = TypeParamTypes(spec->decl, actuals, ctx);
  TypedefRegistryGuard type_param_guard(&type_params, nullptr);
  const TypedefMap kNamedTypes = ClassNamedTypes(spec->decl, type_params, ctx);
  for (auto& prop : spec->properties) {
    const ClassMember* member = DeclaredProperty(spec->decl, prop.name);
    if (member == nullptr || NamesNestedClass(member->data_type, *spec))
      continue;
    const DataType& type = *TypeOfThisNamed(&member->data_type, spec, ctx);
    if (SizeInPlaceProperty(prop, *member, spec, scope, ctx) ||
        SizeTypedefProperty(prop, type, spec, scope, ctx))
      continue;
    uint32_t width = ClassScopedTypeWidth(type, kNamedTypes, scope);
    if (width == 0)
      width = SpecializationTypeWidth(
          ClassPropertyType(type, spec->decl, type_params), spec, ctx);
    if (width == 0) continue;
    prop.width = width;
    prop.width_is_declared = true;
    if (TypeParamNamedBy(spec->decl, type.type_name).empty()) continue;
    const auto kActual = type_params.find(type.type_name);
    const std::string_view kLayout =
        kActual == type_params.end()
            ? std::string_view{}
            : ActualLayoutKey(*spec, type.type_name, kActual->second, scope,
                              ctx);
    if (!kLayout.empty()) prop.type_name = kLayout;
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
  if (dim->kind != ExprKind::kBinary || dim->op != TokenKind::kColon) {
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
  BindSpecializationBase(spec, spelled, ctx, arena);
  const ScopeMap kConstants = ConstantsOfSpecialization(*spec, values);
  SizePropertiesUnder(spec, kConstants, spelled, ctx, arena);
  SizeDefaultTypeParamProperties(spec, spelled, kConstants, ctx);
  CollectClassEnumMembers(spec, spec->decl, kConstants, ctx, arena);
  TakeParamArrayActuals(spec, spelled);
  SizeBaseTypedefProperties(spec, ctx);
  BuildVTable(spec);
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
  RegisterNestedClassAliases(*spec, ctx, arena);
  InitSpecializationStaticProperties(spec, ctx, arena);
  return spec;
}

ClassTypeInfo* SpecializationOf(ClassTypeInfo* generic,
                                const std::vector<DataType>& actuals,
                                SimContext& ctx, Arena& arena) {
  return SpecializationReading(
      generic, actuals,
      [&](Expr* bound) { return WrittenBound(bound, ctx, arena); }, ctx, arena);
}

ClassTypeInfo* SpecializationReading(ClassTypeInfo* generic,
                                     const std::vector<DataType>& actuals,
                                     const BoundReader& read, SimContext& ctx,
                                     Arena& arena) {
  if (generic == nullptr || actuals.empty()) return generic;
  const std::vector<DataType> kSpelled =
      WithBoundsRead(SpelledActuals(generic->decl, actuals), read, arena);
  const std::vector<DataType> kFolded =
      WithBoundsRead(TypesOfTheReader(kSpelled, ctx), read, arena);
  ParamValues values;
  std::string key = SpecializationKey(
      generic, {.spelled = &kSpelled, .sized = &kFolded}, ctx, arena, values);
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
        {.spelled = &kSpelled, .sized = &kFolded, .values = &values}, ctx,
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
  if (info->parent == nullptr || info->decl->base_class_type_params.empty())
    return;
  ClassTypeInfo* base = info->parent->generic;
  ClassTypeInfo* spec = BaseUnderOwnParams(info, base, ctx, arena);
  if (spec == base) return;
  info->parent = spec;
  SizePropertiesUnder(info,
                      ConstantsOfDeclaration(*info, *info->unit_constants), {},
                      ctx, arena);
  for (const auto& p : info->properties) {
    if (p.is_static && DeclaredProperty(info->decl, p.name) != nullptr)
      CreateStaticProperty(info, p, arena);
  }
  BuildVTable(info);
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
  const bool kFirst = prefix.empty();
  if (!kFirst) prefix += "::";
  prefix += name;
  if (cls != nullptr) return ctx.NestedClassType(cls, name);
  return kFirst ? FirstScopeClass(name, package, ctx)
                : ctx.FindClassType(prefix);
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
    cls = ScopeClassNamed(cls, prefix, name, package, ctx);
    const std::vector<DataType>* actuals = ActualsAlong(type, name, scope);
    if (actuals != nullptr) cls = SpecializationOf(cls, *actuals, ctx, arena);
    scope = name;
  }
  return ctx.NestedClassType(cls, type.type_name);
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
  ClassTypeInfo* nested = ctx.NestedClassType(
      ScopeNamedSpecialization(base->lhs, ctx, arena), base->rhs->text);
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
  if (base->has_param_spec) {
    if (base->elements.empty()) return generic;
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
  const ClassTypeInfo* spec = ScopeNamedSpecialization(expr->lhs, ctx, arena);
  if (spec == nullptr) return false;
  return TryInheritedStaticMember(spec, expr->rhs->text, ctx, out);
}

}  // namespace delta
