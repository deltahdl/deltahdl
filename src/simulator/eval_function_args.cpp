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
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/assoc_index.h"
#include "simulator/class_object.h"
#include "simulator/declared_class_key.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_class_sync.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/process.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/stmt_exec.h"
#include "simulator/variable.h"
#include "simulator/virtual_interface.h"

namespace delta {

static bool IsMethodOfObject(const ModuleItem* func, const ClassObject* self) {
  if (self == nullptr) return false;
  for (const ClassTypeInfo* t = self->type; t != nullptr; t = t->parent) {
    auto it = t->methods.find(std::string(func->name));
    if (it != t->methods.end() && it->second == func) return true;
  }
  return false;
}

bool CalleeOwnsThis(const ModuleItem& func, SimContext& ctx) {
  return !func.is_static_method && IsMethodOfObject(&func, ctx.CurrentThis());
}

int ResolveArgIndex(const ModuleItem* func, const Expr* expr,
                    size_t param_idx) {
  if (expr->arg_names.empty()) {
    return (param_idx < expr->args.size()) ? static_cast<int>(param_idx) : -1;
  }

  size_t positional_count = expr->args.size() - expr->arg_names.size();
  if (param_idx < positional_count) {
    return static_cast<int>(param_idx);
  }
  auto param_name = func->func_args[param_idx].name;
  for (size_t j = 0; j < expr->arg_names.size(); ++j) {
    if (expr->arg_names[j] == param_name)
      return static_cast<int>(positional_count + j);
  }
  return -1;
}

Expr* ActualOf(const ModuleItem* func, const Expr* call, size_t formal) {
  const int kIndex = ResolveArgIndex(func, call, formal);
  return kIndex < 0 ? nullptr : call->args[static_cast<size_t>(kIndex)];
}

DeclarationScopeBelow::DeclarationScopeBelow(const ModuleItem* func,
                                             SimContext& ctx)
    : ctx_(ctx), object_(ctx) {
  if (const Process* proc = ctx.CurrentProcess())
    in_callee_.emplace(ctx.InstancePrefixOverride(), proc->inst_prefix);
  Scope callee = ctx.DetachScope();
  ctx.PushScope();
  ctx.EnterSubroutinePackage(func);
  ctx.RestoreScope(std::move(callee));
}

DeclarationScopeBelow::~DeclarationScopeBelow() {
  Scope callee = ctx_.DetachScope();
  ctx_.PopScope();
  ctx_.RestoreScope(std::move(callee));
}

static void RegisterValueArgClassType(const FunctionArg& param,
                                      SimContext& ctx) {
  InstancePrefixOverride in_callee(ctx.InstancePrefixOverride(),
                                   CalleeInstancePrefix(ctx));
  const DataType& dt =
      *TypeOfThisNamed(&param.data_type, ctx.CurrentMethodClass(), ctx);
  RecordHandleClass(param.name, dt, DeclaredHandleKey(dt, ctx, ctx.GetArena()),
                    ctx);
}

static bool TryBindRefArg(const Expr* call_arg, std::string_view param_name,
                          SimContext& ctx) {
  if (call_arg->kind != ExprKind::kIdentifier) return false;
  Variable* target = nullptr;
  {
    CalleeScopeAside aside(ctx);
    if (!StartsAtAClassMember(call_arg, ctx))
      target = ctx.FindVariable(IdentifierLookupKey(call_arg));
  }
  if (!target) return false;
  ctx.AliasLocalVariable(param_name, target);
  return true;
}

template <typename Bind>
static void InCalleeScope(SimContext& ctx, Bind bind) {
  std::vector<Scope> stack = ctx.SwapScopeStack({});
  if (!stack.empty()) bind(stack.back());
  ctx.SwapScopeStack(std::move(stack));
}

struct AggregateStorage {
  QueueObject* queue = nullptr;
  AssocArrayObject* assoc = nullptr;
  ArrayInfo* info = nullptr;
  Variable* holder = nullptr;
};

static AggregateStorage FindAggregateStorage(std::string_view name,
                                             SimContext& ctx) {
  CalleeScopeAside aside(ctx);
  AggregateStorage storage;
  storage.queue = ctx.FindQueue(name);
  storage.assoc = ctx.FindAssocArray(name);
  storage.info = ctx.FindArrayInfo(name);
  storage.holder = ctx.FindVariable(name);
  return storage;
}

static void AliasAggregateObjects(const AggregateStorage& storage,
                                  std::string_view formal, SimContext& ctx) {
  InCalleeScope(ctx, [&](Scope& frame) {
    if (storage.queue) frame.queues[formal] = storage.queue;
    if (storage.assoc) frame.assoc_arrays[formal] = storage.assoc;
  });
  if (storage.holder) ctx.AliasLocalVariable(formal, storage.holder);
}

static void AliasFixedArrayElements(std::string_view actual,
                                    std::string_view formal,
                                    const ArrayInfo& info, SimContext& ctx,
                                    Arena& arena) {
  const uint32_t kCount = ArrayElementCount(info);
  for (uint32_t k = 0; k < kCount; ++k) {
    const std::string kSuffix = ArrayElementSuffixAt(info, k);
    const AggregateStorage kElement =
        FindAggregateStorage(std::string(actual) + kSuffix, ctx);
    AliasAggregateObjects(
        kElement, *arena.Create<std::string>(std::string(formal) + kSuffix),
        ctx);
  }
}

static bool TryBindRefQueuePropertyArg(const Expr* call_arg,
                                       const FunctionArg& param,
                                       SimContext& ctx, Arena& arena) {
  if (param.unpacked_dims.empty()) return false;
  AggregateStorage storage;
  {
    CalleeScopeAside aside(ctx);
    storage.queue = FindQueueOfBase(call_arg, ctx, arena);
  }
  if (storage.queue == nullptr) return false;
  AliasAggregateObjects(storage, param.name, ctx);
  return true;
}

static bool TryBindRefAggregateArg(const Expr* call_arg,
                                   const FunctionArg& param, SimContext& ctx,
                                   Arena& arena) {
  if (call_arg->kind == ExprKind::kMemberAccess)
    return TryBindRefQueuePropertyArg(call_arg, param, ctx, arena);
  if (call_arg->kind != ExprKind::kIdentifier) return false;
  std::string actual = IdentifierLookupKey(call_arg);
  AggregateStorage storage = FindAggregateStorage(actual, ctx);
  if (!storage.queue && !storage.assoc && !storage.info)
    return TryBindRefQueuePropertyArg(call_arg, param, ctx, arena);
  AliasAggregateObjects(storage, param.name, ctx);
  if (storage.info) {
    ctx.RegisterArrayInScope(param.name, *storage.info);
    if (!storage.queue)
      AliasFixedArrayElements(actual, param.name, *storage.info, ctx, arena);
  }
  return true;
}

static bool SelectsFromAName(const Expr* actual) {
  return actual->kind == ExprKind::kSelect &&
         actual->base->kind == ExprKind::kIdentifier;
}

static void TakeDeclaredType(Variable* formal, const DataType& type,
                             SimContext& ctx) {
  MarkDeclaredType(formal, type, ctx);
  formal->is_4state = DeclaredTypeIs4State(type, ctx);
}

static bool TryBindQueueElementRef(const Expr* call_arg,
                                   const FunctionArg& param, SimContext& ctx,
                                   Arena& arena) {
  if (!SelectsFromAName(call_arg)) return false;
  QueueObject* q = nullptr;
  std::optional<size_t> pos;
  {
    CalleeScopeAside aside(ctx);
    q = ctx.FindQueue(call_arg->base->text);
    if (q == nullptr) return false;
    pos = HeldQueuePosition(call_arg->index, *q, ctx, arena);
  }
  if (!pos) return false;

  if (param.data_type.kind != DataTypeKind::kImplicit) {
    uint32_t param_width = DeclaredTypeWidth(param.data_type, ctx);
    if (param_width != q->elem_width) return false;
  }

  auto* var = ctx.CreateLocalVariable(param.name, q->elem_width);
  var->value = q->elements[*pos];
  TakeDeclaredType(var, param.data_type, ctx);

  q->AllocateIdsForAppended();
  ctx.RecordQueueRef({q, q->element_ids[*pos], var, call_arg->base->text});
  return true;
}

void WritebackQueueRefs(SimContext& ctx) {
  auto bindings = ctx.PopQueueRefFrame();
  for (const auto& b : bindings) {
    auto& ids = b.queue->element_ids;
    auto it = std::find(ids.begin(), ids.end(), b.element_id);
    if (it == ids.end()) continue;
    auto pos = static_cast<size_t>(it - ids.begin());
    if (pos < b.queue->elements.size()) {
      b.queue->elements[pos] = b.local_var->value;
      NotifyOwningVar(ctx, b.var_name);
    }
  }
}

template <typename Elements, typename Key>
static Logic4Vec ElementHeldAt(Elements& elements, const Key& key,
                               const AssocRefBinding& binding,
                               SimContext& ctx) {
  if (!elements.contains(key)) {
    elements[key] = AssocAllocValue(binding.assoc, ctx.GetArena());
    NotifyOwningVar(ctx, binding.var_name);
  }
  return elements.at(key);
}

static Logic4Vec ReferencedAssocElement(const Logic4Vec& index, SimContext& ctx,
                                        AssocRefBinding& binding) {
  AssocArrayObject& aa = *binding.assoc;
  binding.is_string_key = aa.is_string_key;
  if (aa.is_string_key) {
    binding.str_key = AssocStringKey(index);
    return ElementHeldAt(aa.str_data, binding.str_key, binding, ctx);
  }
  binding.int_key =
      AssocIntKey(index, aa.is_wildcard, aa.index_width, aa.is_index_signed);
  return ElementHeldAt(aa.int_data, binding.int_key, binding, ctx);
}

static bool SelectsAssocElement(const Expr* call_arg, SimContext& ctx,
                                Arena& arena, AssocRefBinding& binding,
                                Logic4Vec& element) {
  CalleeScopeAside aside(ctx);
  binding.assoc = ctx.FindAssocArray(call_arg->base->text);
  if (binding.assoc == nullptr) return false;
  binding.var_name = call_arg->base->text;
  element = ReferencedAssocElement(EvalExpr(call_arg->index, ctx, arena), ctx,
                                   binding);
  return true;
}

static bool TryBindAssocElementRef(const Expr* call_arg,
                                   const FunctionArg& param, SimContext& ctx,
                                   Arena& arena) {
  if (!SelectsFromAName(call_arg)) return false;
  AssocRefBinding binding;
  Logic4Vec element;
  if (!SelectsAssocElement(call_arg, ctx, arena, binding, element))
    return false;
  const uint32_t kWidth = binding.assoc->elem_width;
  binding.local_var = ctx.CreateLocalVariable(param.name, kWidth);
  TakeDeclaredType(binding.local_var, param.data_type, ctx);
  binding.local_var->value = element;
  ctx.RecordAssocRef(binding);
  return true;
}

void WritebackAssocRefs(SimContext& ctx) {
  auto bindings = ctx.PopAssocRefFrame();
  for (const auto& b : bindings) {
    if (b.is_string_key) {
      b.assoc->str_data[b.str_key] = b.local_var->value;
    } else {
      b.assoc->int_data[b.int_key] = b.local_var->value;
    }
    NotifyOwningVar(ctx, b.var_name);
  }
}

struct ActualValue {
  Logic4Vec value;
  std::string tag;
};

static ActualValue ResolveArgValue(const FunctionArg& param, const Expr* actual,
                                   SimContext& ctx, Arena& arena) {
  ActualValue resolved;
  if (actual != nullptr) {
    CalleeScopeAside aside(ctx);
    if (TryEvalPatternActual(param, actual, ctx, arena, resolved.value))
      return resolved;
    resolved.value = EvalWithReturnedTag(actual, ctx, arena, resolved.tag);
    return resolved;
  }
  resolved.value = param.default_value
                       ? EvalDefaultInDeclScope(param.default_value, ctx, arena)
                       : MakeLogic4Vec(arena, 32);
  return resolved;
}

static bool TryBindFixedArrayElementRef(const Expr* call_arg,
                                        const FunctionArg& param,
                                        SimContext& ctx, Arena& arena) {
  if (!SelectsFromAName(call_arg)) return false;
  Variable* elem = nullptr;
  {
    CalleeScopeAside aside(ctx);
    if (!ctx.FindArrayInfo(call_arg->base->text)) return false;
    auto idx = EvalExpr(call_arg->index, ctx, arena).ToUint64();
    elem = ctx.FindVariable(std::string(call_arg->base->text) + "[" +
                            std::to_string(idx) + "]");
  }
  if (!elem) return false;
  elem->is_virtual_interface = DeclaresAVirtualInterface(param.data_type, ctx);
  ctx.AliasLocalVariable(param.name, elem);
  return true;
}

struct ActualArgRef {
  const Expr* expr;
  std::string_view result_tag;
};

static void RegisterValueArgStructType(const FunctionArg& param,
                                       const ActualArgRef& ref,
                                       SimContext& ctx);

static bool TryBindRefPropertyArg(const Expr* call_arg,
                                  const FunctionArg& param, SimContext& ctx,
                                  Arena& arena) {
  if (param.is_const || !param.unpacked_dims.empty()) return false;
  ClassObject* obj = nullptr;
  std::string key;
  {
    CalleeScopeAside aside(ctx);
    if (!RefPropertyTarget(call_arg, ctx, arena, obj, key)) return false;
  }
  Variable* cell = obj->AcquireRefCell(key, arena);
  TakeDeclaredType(cell, param.data_type, ctx);
  cell->copied_back = true;
  ctx.AliasLocalVariable(param.name, cell);
  return true;
}

static bool TryBindRefVariable(const Expr* actual, const FunctionArg& param,
                               SimContext& ctx, Arena& arena) {
  if (TryBindRefPropertyArg(actual, param, ctx, arena)) return true;
  if (TryBindRefArg(actual, param.name, ctx)) {
    RegisterValueArgStructType(param, {actual, {}}, ctx);
    return true;
  }
  return TryBindQueueElementRef(actual, param, ctx, arena) ||
         TryBindAssocElementRef(actual, param, ctx, arena) ||
         TryBindFixedArrayElementRef(actual, param, ctx, arena);
}

static bool TryBindRefDirectionArg(const Expr* actual, const FunctionArg& param,
                                   SimContext& ctx, Arena& arena) {
  if (TryBindRefAggregateArg(actual, param, ctx, arena)) {
    RegisterValueArgClassType(param, ctx);
    return true;
  }
  if (!TryBindRefVariable(actual, param, ctx, arena)) return false;
  RegisterValueArgClassType(param, ctx);
  RecordVariableEnumType(param.name, param.data_type, ctx);
  return true;
}

static bool TryBindRefFormal(const ModuleItem* func, const FunctionArg& param,
                             const Expr* actual, SimContext& ctx,
                             Arena& arena) {
  const Expr* bound = actual != nullptr ? actual : param.default_value;
  if (bound == nullptr || param.direction != Direction::kRef) return false;
  std::optional<DeclarationScopeBelow> declared;
  if (actual == nullptr) declared.emplace(func, ctx);
  if (!TryBindRefDirectionArg(bound, param, ctx, arena)) return false;
  BindRefSyncFormal(param, bound, func, ctx, arena);
  return true;
}

static std::string ActualTag(const ActualArgRef& ref, SimContext& ctx) {
  const Expr* actual = ref.expr;
  if (actual == nullptr) return {};
  if (actual->kind != ExprKind::kIdentifier) return std::string(ref.result_tag);
  CalleeScopeAside aside(ctx);
  std::string key = TagKeyOfName(DeclaredKindsKey(actual), ctx);
  return std::string(ctx.GetVariableTag(key));
}

static bool TryBindIdentifierActualLayout(const FunctionArg& param,
                                          const Expr* actual, SimContext& ctx) {
  if (actual == nullptr || actual->kind != ExprKind::kIdentifier) return false;
  const StructTypeInfo* sinfo = nullptr;
  {
    CalleeScopeAside aside(ctx);
    sinfo = StructLayoutOfName(DeclaredKindsKey(actual), ctx);
  }
  return sinfo != nullptr && ctx.RecordLocalLayout(param.name, sinfo);
}

static void RegisterValueArgStructType(const FunctionArg& param,
                                       const ActualArgRef& ref,
                                       SimContext& ctx) {
  const Expr* actual = ref.expr;
  if (actual && TryBindTaggedActual(param, actual, ctx)) return;
  if (!TryBindInlineAggregateFormal(param, ctx) &&
      !TryBindIdentifierActualLayout(param, actual, ctx) &&
      !TryBindNamedAggregateFormal(param, ctx)) {
    return;
  }
  const StructTypeInfo* layout = ctx.GetVariableStructType(param.name);
  if (!layout->is_union || param.direction == Direction::kOutput) return;
  ctx.SetVariableTag(TagKeyOfName(param.name, ctx), ActualTag(ref, ctx));
}

static bool TryReuseStaticFormal(const FunctionArg& param,
                                 const ActualArgRef& actual,
                                 const Logic4Vec& val, const ModuleItem* func,
                                 SimContext& ctx) {
  if (!func->is_static) return false;
  auto* existing = ctx.FindStaticFuncVar(func->name, param.name);
  if (existing == nullptr) return false;
  ctx.AliasLocalVariable(param.name, existing);
  if (param.direction != Direction::kOutput) {
    existing->value = val;
    if (!existing->is_4state) CoerceTo2State(existing->value);
  }
  RegisterValueArgStructType(param, actual, ctx);
  RegisterValueArgClassType(param, ctx);
  return true;
}

static bool DeclaredKindIsIntegral(DataTypeKind kind) {
  switch (kind) {
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
    case DataTypeKind::kBit:
    case DataTypeKind::kByte:
    case DataTypeKind::kShortint:
    case DataTypeKind::kInt:
    case DataTypeKind::kLongint:
    case DataTypeKind::kInteger:
    case DataTypeKind::kTime:
      return true;
    default:
      return false;
  }
}

void MarkDeclaredType(Variable* var, const DataType& type, SimContext& ctx) {
  var->is_signed = DeclaredTypeIsSigned(type, ctx);
  var->is_string = DeclaredTypeIsString(type, ctx);
  var->is_real = DeclaredTypeIsReal(type, ctx);
  var->is_virtual_interface = DeclaresAVirtualInterface(type, ctx);
}

static Logic4Vec ConvertToFormalType(Logic4Vec val, const DataType& dt,
                                     uint32_t formal_width, SimContext& ctx,
                                     Arena& arena) {
  if (formal_width == 0) return val;
  if (val.is_real && DeclaredKindIsIntegral(dt.kind))
    return ConvertRealForKnownLhs(val, false, formal_width, arena);
  if (DeclaredTypeIsReal(dt, ctx))
    return ConvertRealForKnownLhs(val, true, formal_width, arena);
  if (formal_width != val.width) return ResizeToWidth(val, formal_width, arena);
  return val;
}

static void BindValueArg(const FunctionArg& param, const Expr* actual,
                         const ModuleItem* func, SimContext& ctx,
                         Arena& arena) {
  ActualValue resolved = ResolveArgValue(param, actual, ctx, arena);
  auto val = OwnRhsWords(resolved.value, arena);
  ActualArgRef bound{actual, resolved.tag};
  const auto& dt = param.data_type;
  if (dt.kind != DataTypeKind::kImplicit) {
    val = ConvertToFormalType(
        val, dt, FormalWidthSeenFromCallee(dt, ctx, arena), ctx, arena);
  }
  if (param.direction == Direction::kOutput)
    val = OutputFormalDefault(dt, val.width, ctx, arena);

  SyncHandle sync = SyncActualOf(param, actual, func, ctx, arena);
  if (TryReuseStaticFormal(param, bound, val, func, ctx)) {
    BindSyncFormal(sync, ctx.FindLocalVariable(param.name), ctx);
    return;
  }

  auto* var = ctx.CreateLocalVariable(
      param.name, val.width, DeclaredTypeIsSigned(param.data_type, ctx));
  var->is_4state = DeclaredTypeIs4State(param.data_type, ctx);
  var->declared_type = &param.data_type;
  var->is_string = DeclaredTypeIsString(dt, ctx);
  var->is_real = DeclaredTypeIsReal(dt, ctx);
  if (param.unpacked_dims.empty()) RecordVariableEnumType(param.name, dt, ctx);
  var->is_virtual_interface = DeclaresAVirtualInterface(dt, ctx);
  var->is_event = dt.kind == DataTypeKind::kEvent;
  var->copied_back = param.direction == Direction::kRef;
  var->value = val;
  var->value.is_signed = var->is_signed;
  if (!var->is_4state) CoerceTo2State(var->value);
  if (func->is_static) ctx.SaveStaticFuncVar(func->name, param.name, var);
  RegisterValueArgStructType(param, bound, ctx);
  RegisterValueArgClassType(param, ctx);
  BindSyncFormal(sync, var, ctx);
}

static void BindFunctionArg(const ModuleItem* func, const FunctionArg& param,
                            Expr* actual, SimContext& ctx, Arena& arena) {
  std::optional<CallResultReceiverScope> held;
  if (actual != nullptr && param.direction != Direction::kOutput) {
    CalleeScopeAside aside(ctx);
    held.emplace(actual, ctx, arena);
  }
  if (TryBindEventFormal({.func = func, .formal = param, .actual = actual},
                         ctx))
    return;
  if (TryBindRefFormal(func, param, actual, ctx, arena)) return;
  const FunctionArg& formal = *FormalSeenFromCallee(param, ctx, arena);
  if (actual != nullptr && TryBindArrayArg(actual, formal, func, ctx, arena)) {
    RegisterValueArgClassType(formal, ctx);
    KeepStaticArrayFormal(func, param, ctx, arena);
    return;
  }
  BindValueArg(formal, actual, func, ctx, arena);
}

void BindFunctionArgs(const ModuleItem* func, const Expr* expr, SimContext& ctx,
                      Arena& arena) {
  CalleeOwnership owned(CalleeOwnsThis(*func, ctx), func->is_static_method);
  for (size_t i = 0; i < func->func_args.size(); ++i) {
    BindFunctionArg(func, func->func_args[i], ActualOf(func, expr, i), ctx,
                    arena);
  }
  DeclareFormalEnumConstants(*func, ctx, arena);
}

}  // namespace delta
