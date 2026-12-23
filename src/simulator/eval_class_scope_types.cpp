#include "simulator/eval_class_scope_types.h"

#include <cstdint>
#include <cstdlib>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "elaborator/type_spelled_by.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/class_specialization_key.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

namespace delta {

static const DataType* BoundOrRunningType(std::string_view name,
                                          SimContext& ctx) {
  const DataType* bound = ctx.FindScopeTypeActual(name);
  return bound != nullptr ? bound : RunningTypeActual(name, ctx);
}

uint32_t ScopedTypeParamWidth(std::string_view name, SimContext& ctx) {
  const DataType* actual = BoundOrRunningType(name, ctx);
  return actual != nullptr ? DeclaredTypeWidth(*actual, ctx) : 0;
}

static const ClassTypeInfo* RunningParameterizedClass(SimContext& ctx) {
  const ClassTypeInfo* cls = ctx.CurrentMethodClass();
  return cls != nullptr && !cls->decl->params.empty() ? cls : nullptr;
}

static const ClassMember* RunningClassProperty(std::string_view name,
                                               SimContext& ctx) {
  const ClassTypeInfo* cls = RunningParameterizedClass(ctx);
  if (cls == nullptr) return nullptr;
  for (const ClassMember* m : cls->decl->members) {
    if (m->kind == ClassMemberKind::kProperty && !m->is_param &&
        m->name == name)
      return m;
  }
  return nullptr;
}

static std::string_view WrittenName(const Expr* op) {
  if (op->type_value != nullptr)
    return IsBareTypeName(*op->type_value) ? op->type_value->type_name
                                           : std::string_view{};
  if (op->lhs->kind == ExprKind::kIdentifier && op->lhs->scope_prefix.empty())
    return op->lhs->text;
  return {};
}

struct RunningOperandType {
  DataType type;
  bool through_class = false;
  uint32_t held_width = 0;
};

static uint32_t HeldWidth(std::string_view name, SimContext& ctx) {
  const ClassObject* self = ctx.CurrentThis();
  if (self == nullptr) return 0;
  auto held = self->properties.find(std::string(name));
  return held != self->properties.end() ? held->second.width : 0;
}

static const Variable* RunningMethodLocal(std::string_view name,
                                          SimContext& ctx) {
  if (RunningParameterizedClass(ctx) == nullptr) return nullptr;
  const Variable* local = ctx.FindLocalVariable(name);
  const bool kScalar = ctx.FindArrayInfo(name) == nullptr &&
                       ctx.FindQueue(name) == nullptr &&
                       ctx.FindAssocArray(name) == nullptr;
  return local != nullptr && local->declared_type != nullptr && kScalar
             ? local
             : nullptr;
}

static uint32_t EvaluatedWidth(const DataType& type, SimContext& ctx) {
  if (type.packed_dim_left == nullptr || type.packed_dim_right == nullptr ||
      !type.extra_packed_dims.empty())
    return 0;
  Arena& arena = ctx.GetArena();
  const auto kLeft = static_cast<int64_t>(
      EvalExpr(type.packed_dim_left, ctx, arena).ToUint64());
  const auto kRight = static_cast<int64_t>(
      EvalExpr(type.packed_dim_right, ctx, arena).ToUint64());
  return static_cast<uint32_t>(std::abs(kLeft - kRight) + 1);
}

static const ModuleItem* RunningClassTypedef(std::string_view name,
                                             SimContext& ctx) {
  const ClassTypeInfo* cls = RunningParameterizedClass(ctx);
  const ModuleItem* item =
      cls != nullptr ? ClassScopeTypedefItem(cls, name) : nullptr;
  return item != nullptr && item->unpacked_dims.empty() ? item : nullptr;
}

static std::optional<RunningOperandType> DeclaredOperandType(
    const DataType& declared, uint32_t held_width, SimContext& ctx) {
  if (IsBareTypeName(declared)) {
    if (const DataType* actual = BoundOrRunningType(declared.type_name, ctx))
      return RunningOperandType{*actual, true};
    if (const ModuleItem* item = RunningClassTypedef(declared.type_name, ctx))
      return DeclaredOperandType(item->typedef_type,
                                 EvaluatedWidth(item->typedef_type, ctx), ctx);
  }
  return RunningOperandType{declared, true, held_width};
}

static std::optional<RunningOperandType> PropertyType(const ClassMember& prop,
                                                      SimContext& ctx) {
  if (!prop.unpacked_dims.empty()) return std::nullopt;
  return DeclaredOperandType(prop.data_type, HeldWidth(prop.name, ctx), ctx);
}

static std::optional<RunningOperandType> TypeOfRunningOperand(const Expr* op,
                                                              SimContext& ctx) {
  const std::string_view kName = WrittenName(op);
  if (!kName.empty()) {
    if (const Variable* local = RunningMethodLocal(kName, ctx))
      return DeclaredOperandType(*local->declared_type,
                                 EvaluatedWidth(*local->declared_type, ctx),
                                 ctx);
    if (const DataType* actual = BoundOrRunningType(kName, ctx))
      return RunningOperandType{*actual, true};
    if (const ClassMember* prop = RunningClassProperty(kName, ctx))
      return PropertyType(*prop, ctx);
    if (const ModuleItem* item = RunningClassTypedef(kName, ctx))
      return DeclaredOperandType(item->typedef_type,
                                 EvaluatedWidth(item->typedef_type, ctx), ctx);
  }
  if (op->type_value == nullptr) return std::nullopt;
  return RunningOperandType{*op->type_value};
}

std::optional<bool> RunningClassTypeRefsMatch(const Expr* a, const Expr* b,
                                              SimContext& ctx) {
  std::optional<RunningOperandType> type_a = TypeOfRunningOperand(a, ctx);
  std::optional<RunningOperandType> type_b = TypeOfRunningOperand(b, ctx);
  if (!type_a || !type_b || (!type_a->through_class && !type_b->through_class))
    return std::nullopt;
  const ClassTypeInfo* from = ctx.CurrentMethodClass();
  return TypeKeySeenFrom(type_a->type, from, type_a->held_width, ctx) ==
         TypeKeySeenFrom(type_b->type, from, type_b->held_width, ctx);
}

uint32_t SpecializationTypeParamWidth(const Expr* scope, SimContext& ctx,
                                      Arena& arena) {
  const ClassTypeInfo* spec = ScopeNamedSpecialization(scope->lhs, ctx, arena);
  const std::string_view kName = scope->rhs->text;
  if (spec == nullptr || spec->param_actuals == nullptr ||
      spec->decl->type_param_names.count(kName) == 0) {
    return 0;
  }
  return DeclaredTypeWidth(*TypeParamOfSpecialization(*spec, kName), ctx);
}

}  // namespace delta
