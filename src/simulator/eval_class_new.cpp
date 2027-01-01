#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/covergroup_instance.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_element_queue.h"
#include "simulator/eval_class_params.h"
#include "simulator/eval_class_sync.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"

namespace delta {

static void StoreClassPropertyDefault(const ClassTypeInfo* info,
                                      const ClassTypeInfo::PropertyInfo& prop,
                                      const Logic4Vec& val, ClassObject* obj,
                                      Arena& arena) {
  const std::string kSlot = prop.IsArray() || prop.dim_sizes.size() >= 2
                                ? obj->SlotName(prop.name, info)
                                : std::string(prop.name);
  if (prop.is_dynamic) {
    obj->properties[ClassArraySizeKey(kSlot)] = MakeLogic4VecVal(arena, 32, 0);
    return;
  }
  if (prop.dim_sizes.size() >= 2) {
    ArrayInfo shape;
    shape.dim_los = prop.dim_los;
    shape.dim_sizes = prop.dim_sizes;
    for (const std::string& leaf : MultiDimLeafSuffixes(shape))
      obj->properties[kSlot + leaf] = OwnRhsWords(val, arena);
    return;
  }
  if (prop.array_size > 0) {
    for (uint32_t i = 0; i < prop.array_size; ++i) {
      obj->properties[ClassArrayElementKey(kSlot, prop.array_lo + i)] =
          OwnRhsWords(val, arena);
    }
    return;
  }
  obj->properties[std::string(prop.name)] = val;
  std::string scoped = std::string(info->name) + "::" + std::string(prop.name);
  obj->properties[scoped] = val;
}

static bool TryInitClassPropertyNew(const ClassTypeInfo* info,
                                    const ClassTypeInfo::PropertyInfo& prop,
                                    SimContext& ctx, Arena& arena,
                                    Logic4Vec& out) {
  const Expr* init = prop.init_expr;
  if (init->kind != ExprKind::kCall || init->text != "new") return false;
  if (auto handle = CovergroupPropertyNew(info, prop.name, init, ctx, arena)) {
    out = *handle;
    return true;
  }
  if (BuiltinClassOfProperty(info, prop.name, ctx) == "weak_reference") {
    out = EvalWeakReferenceNew(init, ctx, arena);
    return true;
  }
  out = EvalClassNew(PropertyClassName(ctx.CurrentThis(), info, prop.name, ctx),
                     init, ctx, arena, init->range.start);
  return true;
}

using TypeBindings = std::unordered_map<std::string_view, const DataType*>;

struct Construction {
  ClassObject* obj;
  const Expr* new_expr;
  SimContext& ctx;
  Arena& arena;
  TypeBindings types;
  size_t caller_depth = 0;
  ClassObject* caller_this = nullptr;
  const ClassTypeInfo* caller_class = nullptr;
};

class CallersScope {
 public:
  explicit CallersScope(const Construction& c) : ctx_(c.ctx) {
    while (ctx_.ScopeDepth() > c.caller_depth)
      levels_.push_back(ctx_.DetachScope());
    ctx_.PushMethodClass(c.caller_class);
    ctx_.PushThis(c.caller_this);
  }
  ~CallersScope() {
    ctx_.PopThis();
    ctx_.PopMethodClass();
    for (; !levels_.empty(); levels_.pop_back())
      ctx_.RestoreScope(std::move(levels_.back()));
  }
  CallersScope(const CallersScope&) = delete;
  CallersScope& operator=(const CallersScope&) = delete;

 private:
  SimContext& ctx_;
  std::vector<Scope> levels_;
};

static TypeBindings OwnTypeBindings(const ClassObject* obj) {
  TypeBindings bindings;
  const ClassDecl* decl = obj->type->decl;
  for (const auto& [kPname, kPexpr] : decl->params) {
    if (decl->type_param_names.count(kPname) == 0) continue;
    bindings[kPname] = TypeParamActual(obj, decl, kPname);
  }
  return bindings;
}

static const std::vector<DataType>& BaseTypeActuals(
    const ClassDecl* child, const TypeBindings& child_types) {
  if (child->type_param_names.count(child->base_class) == 0)
    return child->base_class_type_params;
  return child_types.at(child->base_class)->type_params;
}

static TypeBindings BaseTypeBindings(const ClassDecl* child,
                                     const TypeBindings& child_types,
                                     const ClassTypeInfo* base) {
  TypeBindings bindings;
  const ClassDecl* decl = base->decl;
  const std::vector<DataType>& actuals = BaseTypeActuals(child, child_types);
  for (size_t i = 0; i < decl->params.size(); ++i) {
    std::string_view pname = decl->params[i].first;
    if (decl->type_param_names.count(pname) == 0) continue;
    const DataType* actual = ActualForParam(actuals, i, pname);
    if (actual == nullptr) {
      actual = TypeParamActual(nullptr, decl, pname);
    } else if (actual->kind == DataTypeKind::kNamed) {
      auto bound = child_types.find(actual->type_name);
      if (bound != child_types.end()) actual = bound->second;
    }
    bindings[pname] = actual;
  }
  return bindings;
}

static uint32_t BoundPropertyWidth(const ClassTypeInfo::PropertyInfo& prop,
                                   const Construction& c) {
  if (prop.width_is_declared || prop.type_name.empty()) return prop.width;
  auto bound = c.types.find(prop.type_name);
  if (bound == c.types.end()) return prop.width;
  uint32_t width = DeclaredTypeWidth(*bound->second, c.ctx);
  return width != 0 ? width : prop.width;
}

static void BindTypeParamProperty(const ClassTypeInfo* info,
                                  const ClassTypeInfo::PropertyInfo& prop,
                                  const ScopeMap& scope, Construction& c) {
  const ClassDecl* decl = info->decl;
  std::string_view pname = PropertyTypeParam(decl, prop.name);
  auto bound = pname.empty() ? c.types.end() : c.types.find(pname);
  if (bound == c.types.end() ||
      bound->second == TypeParamActual(nullptr, decl, pname))
    return;
  c.obj->bound_property_types[&prop] = bound->second;
  ClassTypeInfo::PropertyInfo held = prop;
  TypeParamPropertyAs(held, decl, *bound->second, scope, c.ctx);
  if (held.width_is_declared == prop.width_is_declared &&
      held.width == prop.width && held.is_signed == prop.is_signed &&
      held.is_4state == prop.is_4state && held.is_string == prop.is_string)
    return;
  c.obj->bound_properties[&prop] = held;
}

static void BindBaseTypeParamProperties(const ClassTypeInfo* child,
                                        Construction& c) {
  const ClassTypeInfo* base = child->parent;
  if (c.types.empty() || base->param_actuals != nullptr) return;
  const ScopeMap kScope = ClassConstantScope(child);
  for (const auto& prop : base->properties)
    BindTypeParamProperty(base, prop, kScope, c);
}

static bool TryStructPropertyDefault(const ClassTypeInfo::PropertyInfo& prop,
                                     SimContext& ctx, Arena& arena,
                                     Logic4Vec& val) {
  if (prop.type_name.empty()) return false;
  const StructTypeInfo* layout = ctx.FindStructType(prop.type_name);
  if (layout == nullptr || layout->total_width != prop.width) return false;
  val = prop.is_4state ? MakeAllX(arena, prop.width)
                       : MakeLogic4VecVal(arena, prop.width, 0);
  ApplyLayoutDefaults(val, *layout, 0, ctx, arena);
  return true;
}

static bool TryInitClassArray(const ClassTypeInfo* info,
                              const ClassTypeInfo::PropertyInfo& prop,
                              Construction& c) {
  if (prop.init_expr == nullptr ||
      (!prop.IsArray() && prop.dim_sizes.size() < 2)) {
    return false;
  }
  uint32_t width = BoundPropertyWidth(prop, c);
  Logic4Vec fill = prop.is_4state ? MakeAllX(c.arena, width)
                                  : MakeLogic4VecVal(c.arena, width, 0);
  StoreClassPropertyDefault(info, prop, fill, c.obj, c.arena);
  return InitClassArray(ClassElementQueueRoot(c.obj, info, prop),
                        prop.init_expr, c.ctx, c.arena);
}

static Logic4Vec UninitializedPropertyValue(
    const ClassTypeInfo::PropertyInfo& prop, Construction& c) {
  const uint32_t kWidth = BoundPropertyWidth(prop, c);
  return prop.is_4state ? MakeAllX(c.arena, kWidth)
                        : MakeLogic4VecVal(c.arena, kWidth, 0);
}

static bool TryInitClassAssocProperty(const ClassTypeInfo* info,
                                      const ClassTypeInfo::PropertyInfo& prop,
                                      Construction& c) {
  if (prop.init_expr == nullptr) return false;
  AssocArrayObject* aa = ClassAssocProperty(c.obj, info, prop.name, c.ctx);
  if (aa == nullptr) return false;
  InitAssocFromDeclInit(prop.init_expr, aa, c.ctx, c.arena);
  StoreClassPropertyDefault(info, prop, UninitializedPropertyValue(prop, c),
                            c.obj, c.arena);
  return true;
}

static Logic4Vec WrittenPropertyValue(const ClassTypeInfo* info,
                                      const ClassTypeInfo::PropertyInfo& prop,
                                      Construction& c) {
  const ConstantEvaluation kConstant(c.ctx, prop.is_param);
  if (prop.ranged_by_its_value != nullptr) {
    return OwnRhsWords(ClassParamSizer(info->decl)
                           .Value(prop.name, prop.ranged_by_its_value,
                                  prop.init_expr, c.ctx, c.arena),
                       c.arena);
  }
  const uint32_t kContextWidth =
      prop.width_is_declared && !prop.is_real ? BoundPropertyWidth(prop, c) : 0;
  return CoerceToObjectProperty(
      c.obj, info, prop.name,
      FitStreamToProperty(
          prop, EvalExpr(prop.init_expr, c.ctx, c.arena, kContextWidth), c.ctx,
          c.arena),
      c.arena);
}

static void InitClassPropertyDefault(
    const ClassTypeInfo* info, const ClassTypeInfo::PropertyInfo& declared,
    Construction& c) {
  const ClassTypeInfo::PropertyInfo& prop = *c.obj->BoundProperty(&declared);
  ClassObject* obj = c.obj;
  SimContext& ctx = c.ctx;
  Arena& arena = c.arena;
  if (prop.element_queue != nullptr) {
    InitClassElementQueues(ClassElementQueueRoot(obj, info, prop),
                           prop.init_expr, ctx, arena);
    return;
  }
  if (prop.init_expr != nullptr &&
      InitClassQueueProperty(obj, info, prop.name, prop.init_expr, ctx)) {
    return;
  }
  if (TryInitClassAssocProperty(info, prop, c)) return;
  if (TryInitClassSyncProperty(obj, info, prop.name, prop.init_expr, ctx))
    return;
  if (TryInitClassArray(info, prop, c)) return;
  Logic4Vec val;
  if (prop.init_expr && TryInitClassPropertyNew(info, prop, ctx, arena, val)) {
    StoreClassPropertyDefault(info, prop, val, obj, arena);
    return;
  }
  if (prop.init_expr) {
    val = WrittenPropertyValue(info, prop, c);
  } else if (!TryStructPropertyDefault(prop, ctx, arena, val)) {
    val = UninitializedPropertyValue(prop, c);
  }
  StoreClassPropertyDefault(info, prop, val, obj, arena);
  if (prop.holds_events)
    StartElementsAsEvents(ClassElementQueueRoot(obj, info, prop), ctx, arena);
}

static bool StoreSpecializationParam(const ClassTypeInfo* info, size_t i,
                                     ClassParamSizer& sizer, ClassObject* obj,
                                     Arena& arena) {
  if (info->param_actuals == nullptr) return false;
  std::string_view pname = info->decl->params[i].first;
  if (info->decl->type_param_names.count(pname) != 0) return false;
  Logic4Vec val =
      OwnRhsWords(info->static_properties.at(std::string(pname)), arena);
  sizer.Record(i, val);
  obj->properties[std::string(pname)] = val;
  obj->properties[std::string(info->name) + "::" + std::string(pname)] = val;
  return true;
}

static void InitClassPropertyDefaults(const ClassTypeInfo* info,
                                      Construction& c) {
  ClassObject* obj = c.obj;
  SimContext& ctx = c.ctx;
  Arena& arena = c.arena;
  for (const auto& prop : info->properties) {
    if (prop.is_static) continue;
    InitClassPropertyDefault(info, prop, c);
  }

  ClassParamSizer sizer(info->decl);
  sizer.UseTypeActuals(info->param_actuals);
  const auto& params = info->decl->params;
  for (size_t i = 0; i < params.size(); ++i) {
    const auto& [kPname, kPexpr] = params[i];
    if (StoreSpecializationParam(info, i, sizer, obj, arena)) continue;
    if (kPexpr) {
      auto val = OwnRhsWords(sizer.Value(i, kPexpr, ctx, arena), arena);
      obj->properties[std::string(kPname)] = val;
      std::string scoped = std::string(info->name) + "::" + std::string(kPname);
      obj->properties[scoped] = val;
    }
  }
  MarkUnboundedClassParams(obj, info->decl);
}

struct ConstructorActuals {
  const Expr* args = nullptr;
  bool are_callers = false;
};

static const ModuleItem* ClassConstructor(const ClassTypeInfo* info) {
  auto it = info->methods.find("new");
  return it == info->methods.end() ? nullptr : it->second;
}

static const Expr* LeadingSuperNew(const ModuleItem* ctor) {
  if (!ctor) return nullptr;
  const auto& body = ctor->func_body_stmts;
  auto first = std::ranges::find_if_not(
      body, [](const Stmt* s) { return DeclaresInBlock(*s); });
  if (first == body.end() || (*first)->kind != StmtKind::kExprStmt)
    return nullptr;
  const Expr* written = (*first)->expr;
  return IsSuperNew(*written) ? written : nullptr;
}

static bool IsSuperNewDefault(const Expr* call) {
  return call->args.size() == 1 && call->args[0] &&
         call->args[0]->kind == ExprKind::kIdentifier &&
         call->args[0]->text == "default";
}

static std::optional<size_t> DefaultArgPosition(const ModuleItem* ctor) {
  if (!ctor) return std::nullopt;
  const auto& args = ctor->func_args;
  auto found = std::ranges::find_if(args, &FunctionArg::is_default);
  if (found == args.end()) return std::nullopt;
  return static_cast<size_t>(found - args.begin());
}

static size_t ConstructorArgCount(const ClassTypeInfo* base) {
  constexpr size_t kBuiltinClassArgs = 1;
  if (base == nullptr) return kBuiltinClassArgs;
  const ModuleItem* ctor = ClassConstructor(base);
  return ctor == nullptr ? 0 : ctor->func_args.size();
}

static const Expr* BaseConstructorCall(std::vector<Expr*> args, Arena& arena) {
  auto* call = arena.Create<Expr>();
  call->kind = ExprKind::kCall;
  call->args = std::move(args);
  return call;
}

static std::vector<Expr*> ArgumentsPassedOn(const ClassTypeInfo* base,
                                            size_t first,
                                            const Expr* new_expr) {
  auto passed = new_expr->args | std::views::drop(first) |
                std::views::take(ConstructorArgCount(base));
  std::vector<Expr*> args(passed.begin(), passed.end());
  return args;
}

static ConstructorActuals BaseConstructorActuals(const ClassTypeInfo* info,
                                                 const ModuleItem* ctor,
                                                 const Expr* new_expr,
                                                 Arena& arena) {
  const Expr* leading = LeadingSuperNew(ctor);
  if (leading && !IsSuperNewDefault(leading)) return {leading, false};
  const ClassDecl* decl = info->decl;
  const std::optional<size_t> kPassedOn = DefaultArgPosition(ctor);
  if (decl->extends_args.empty() &&
      (kPassedOn.has_value() || decl->extends_has_default)) {
    return {
        BaseConstructorCall(
            ArgumentsPassedOn(info->parent, kPassedOn.value_or(0), new_expr),
            arena),
        true};
  }
  return {BaseConstructorCall(decl->extends_args, arena), false};
}

static void EnterClassScope(const ClassTypeInfo& info, SimContext& ctx) {
  ctx.PushScope();
  ctx.EnterSubroutineScope(info.package);
  EnterClassDeclaration(info, ctx);
}

static void EnterLevel(const ClassTypeInfo* info, const ModuleItem* ctor,
                       const Expr* actuals, Construction& c) {
  c.ctx.PushMethodClass(info);
  c.ctx.PushThis(c.obj);
  if (ctor == nullptr) {
    EnterClassScope(*info, c.ctx);
    return;
  }
  c.ctx.PushScope();
  c.ctx.EnterSubroutinePackage(ctor);
  BindFunctionArgs(ctor, actuals, c.ctx, c.arena);
}

static void ConstructLevel(const ClassTypeInfo* info, const Expr* actuals,
                           Construction& c);

static void ConstructBase(const ClassTypeInfo* info,
                          const ConstructorActuals& actuals, Construction& c) {
  std::optional<CallersScope> callers;
  if (actuals.are_callers) callers.emplace(c);
  if (info->parent) {
    ConstructLevel(info->parent, actuals.args, c);
    return;
  }
  BuildBuiltinSyncBase(c.obj, info->decl->base_class, actuals.args, c.ctx,
                       c.arena);
}

static void ConstructBaseThenDefaults(const ClassTypeInfo* info,
                                      const ModuleItem* ctor, Construction& c) {
  TypeBindings own = c.types;
  if (info->parent) {
    c.types = BaseTypeBindings(info->decl, own, info->parent);
    BindBaseTypeParamProperties(info, c);
  }
  ConstructBase(info, BaseConstructorActuals(info, ctor, c.new_expr, c.arena),
                c);
  c.types = std::move(own);
  EnterClassScope(*info, c.ctx);
  InitClassPropertyDefaults(info, c);
  c.ctx.PopScope();
}

static void ConstructLevel(const ClassTypeInfo* info, const Expr* actuals,
                           Construction& c) {
  const ModuleItem* ctor = ClassConstructor(info);
  EnterLevel(info, ctor, actuals, c);
  ConstructBaseThenDefaults(info, ctor, c);
  if (ctor) {
    Variable dummy;
    ExecFunctionBody(ctor, nullptr, &dummy, c.ctx, c.arena);
    WritebackOutputArgs(ctor, actuals, c.ctx, c.arena);
  }
  c.ctx.PopScope();
  c.ctx.PopThis();
  c.ctx.PopMethodClass();
}

static bool IsShallowCopyCall(const Expr* call) { return call->lhs != nullptr; }

static Logic4Vec ShallowCopyOfNewSource(const Expr* call, SimContext& ctx,
                                        Arena& arena) {
  const ClassObject* src =
      ctx.GetClassObject(EvalExpr(call->lhs, ctx, arena).ToUint64());
  if (src == nullptr) {
    ctx.GetDiag().Error(call->range.start,
                        "shallow copy made through a null handle",
                        Subclause("8.4"));
    return MakeLogic4VecVal(arena, 64, kNullClassHandle);
  }
  ClassObject& copy = ctx.AdoptClassObject(src->ShallowCopy(arena));
  GetGlobalVpiContext().NoteObjectCreated(copy);
  return MakeLogic4VecVal(arena, 64, copy.handle);
}

Logic4Vec ConstructObjectOf(const ClassTypeInfo* info, const Expr* new_expr,
                            SimContext& ctx, Arena& arena, SourceLoc loc) {
  if (info->is_abstract) {
    ctx.GetDiag().Error(loc,
                        "cannot construct object of abstract class '" +
                            std::string(info->name) + "'",
                        Subclause("8.21"));
    return MakeLogic4VecVal(arena, 64, kNullClassHandle);
  }
  if (info->is_interface) {
    ctx.GetDiag().Error(loc,
                        "cannot construct object of interface class '" +
                            std::string(info->name) + "'",
                        Subclause("8.26.5"));
    return MakeLogic4VecVal(arena, 64, kNullClassHandle);
  }
  auto made = std::make_unique<ClassObject>();
  ClassObject* obj = made.get();
  obj->type = info;
  const ClassObject* running = ctx.CurrentThis();
  obj->instance =
      running != nullptr ? running->instance : ctx.ActiveInstancePrefix();
  BindSpecializationTypeParams(obj);
  ctx.AdoptClassObject(std::move(made));
  Construction construction{.obj = obj,
                            .new_expr = new_expr,
                            .ctx = ctx,
                            .arena = arena,
                            .types = OwnTypeBindings(obj),
                            .caller_depth = ctx.ScopeDepth(),
                            .caller_this = ctx.CurrentThis(),
                            .caller_class = ctx.CurrentMethodClass()};
  ConstructLevel(info, new_expr, construction);
  GetGlobalVpiContext().NoteObjectCreated(*obj);
  return MakeLogic4VecVal(arena, 64, obj->handle);
}

Logic4Vec NewObjectOf(const ClassTypeInfo* info, const Expr* new_expr,
                      SimContext& ctx, Arena& arena, SourceLoc loc) {
  if (IsShallowCopyCall(new_expr)) {
    return ShallowCopyOfNewSource(new_expr, ctx, arena);
  }
  if (!info) return MakeLogic4VecVal(arena, 64, kNullClassHandle);
  return ConstructObjectOf(info, new_expr, ctx, arena, loc);
}

Logic4Vec EvalClassNew(std::string_view class_type, const Expr* new_expr,
                       SimContext& ctx, Arena& arena, SourceLoc loc) {
  return NewObjectOf(ctx.FindClassType(class_type), new_expr, ctx, arena, loc);
}

Logic4Vec NewObjectForVariable(std::string_view var_name,
                               std::string_view class_type, const Expr* call,
                               SimContext& ctx, Arena& arena) {
  Logic4Vec handle =
      EvalClassNew(class_type, call, ctx, arena, call->range.start);
  if (!IsShallowCopyCall(call)) {
    ApplyClassParamOverrides(var_name, handle.ToUint64(), ctx, arena);
  }
  return handle;
}

}  // namespace delta
