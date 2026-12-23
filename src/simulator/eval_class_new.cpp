#include <cstddef>
#include <cstdint>
#include <optional>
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
  std::string_view class_name =
      PropertyClassName(ctx.CurrentThis(), info, prop.name, ctx);
  if (class_name.empty()) return false;
  out = EvalClassNew(class_name, init, ctx, arena, init->range.start);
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
  if (decl == nullptr) return bindings;
  for (const auto& [kPname, kPexpr] : decl->params) {
    if (decl->type_param_names.count(kPname) == 0) continue;
    if (const DataType* actual = TypeParamActual(obj, decl, kPname))
      bindings[kPname] = actual;
  }
  return bindings;
}

static const std::vector<DataType>* BaseTypeActuals(
    const ClassDecl* child, const TypeBindings& child_types) {
  if (child->type_param_names.count(child->base_class) == 0)
    return &child->base_class_type_params;
  auto bound = child_types.find(child->base_class);
  return bound == child_types.end() ? nullptr : &bound->second->type_params;
}

static TypeBindings BaseTypeBindings(const ClassDecl* child,
                                     const TypeBindings& child_types,
                                     const ClassTypeInfo* base) {
  TypeBindings bindings;
  const ClassDecl* decl = base->decl;
  if (decl == nullptr || child == nullptr) return bindings;
  const std::vector<DataType>* actuals = BaseTypeActuals(child, child_types);
  for (size_t i = 0; i < decl->params.size(); ++i) {
    std::string_view pname = decl->params[i].first;
    if (decl->type_param_names.count(pname) == 0) continue;
    const DataType* actual =
        actuals == nullptr ? nullptr : ActualForParam(*actuals, i, pname);
    if (actual == nullptr) {
      actual = TypeParamActual(nullptr, decl, pname);
    } else if (actual->kind == DataTypeKind::kNamed) {
      auto bound = child_types.find(actual->type_name);
      if (bound != child_types.end()) actual = bound->second;
    }
    if (actual != nullptr) bindings[pname] = actual;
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

  if (info->decl) {
    ClassParamSizer sizer(info->decl);
    sizer.UseTypeActuals(info->param_actuals);
    const auto& params = info->decl->params;
    for (size_t i = 0; i < params.size(); ++i) {
      const auto& [kPname, kPexpr] = params[i];
      if (StoreSpecializationParam(info, i, sizer, obj, arena)) continue;
      if (kPexpr) {
        auto val = OwnRhsWords(sizer.Value(i, kPexpr, ctx, arena), arena);
        obj->properties[std::string(kPname)] = val;
        std::string scoped =
            std::string(info->name) + "::" + std::string(kPname);
        obj->properties[scoped] = val;
      }
    }
    MarkUnboundedClassParams(obj, info->decl);
  }
}

struct ConstructorActuals {
  const Expr* args = nullptr;
  bool are_callers = false;
};

static const ModuleItem* ClassConstructor(const ClassTypeInfo* info) {
  auto it = info->methods.find("new");
  return it == info->methods.end() ? nullptr : it->second;
}

static const Expr* LeadingSuperNewCall(const ModuleItem* ctor) {
  if (!ctor) return nullptr;
  const Stmt* first = nullptr;
  for (const Stmt* s : ctor->func_body_stmts) {
    if (s && s->kind == StmtKind::kVarDecl) continue;
    first = s;
    break;
  }
  if (!first || first->kind != StmtKind::kExprStmt || !first->expr)
    return nullptr;
  const Expr* call = first->expr;
  if (call->kind != ExprKind::kCall) return nullptr;
  MethodCallParts parts;
  if (!ExtractMethodCallParts(call, parts)) return nullptr;
  if (parts.var_name != "super" || parts.method_name != "new") return nullptr;
  return call;
}

static bool IsSuperNewDefault(const Expr* call) {
  return call->args.size() == 1 && call->args[0] &&
         call->args[0]->kind == ExprKind::kIdentifier &&
         call->args[0]->text == "default";
}

bool IsSuperNewRunByConstruction(const Expr* call, SimContext& ctx) {
  if (IsSuperNewDefault(call)) return true;
  const ClassTypeInfo* enclosing = ctx.CurrentMethodClass();
  if (!enclosing) return false;
  return call == LeadingSuperNewCall(ClassConstructor(enclosing));
}

static size_t FindFirstDefaultArgPos(const ModuleItem* method) {
  for (size_t j = 0; j < method->func_args.size(); ++j) {
    if (method->func_args[j].is_default) {
      return j;
    }
  }
  return 0;
}

static size_t FindChildNewDefaultPos(const ClassDecl* child_decl) {
  for (const auto* m : child_decl->members) {
    if (m->kind == ClassMemberKind::kMethod && m->method &&
        m->method->name == "new") {
      return FindFirstDefaultArgPos(m->method);
    }
  }
  return 0;
}

static const Expr* SynthDefaultExtendsArgs(const ClassTypeInfo* base,
                                           const ClassDecl* child_decl,
                                           const Expr* new_expr, Arena& arena) {
  size_t default_pos = FindChildNewDefaultPos(child_decl);

  size_t base_argc = 0;
  const ModuleItem* base_ctor = ClassConstructor(base);
  if (base_ctor) base_argc = base_ctor->func_args.size();
  auto* synth = arena.Create<Expr>();
  synth->kind = ExprKind::kCall;
  for (size_t j = 0; j < base_argc && default_pos + j < new_expr->args.size();
       ++j) {
    synth->args.push_back(new_expr->args[default_pos + j]);
  }
  return synth;
}

static bool ChildNewUsesDefaultArg(const ClassDecl* child_decl) {
  for (const auto* m : child_decl->members) {
    if (m->kind == ClassMemberKind::kMethod && m->method->name == "new") {
      for (const auto& a : m->method->func_args) {
        if (a.is_default) return true;
      }
      return false;
    }
  }
  return false;
}

static ConstructorActuals BaseConstructorActuals(const ClassTypeInfo* info,
                                                 const ModuleItem* ctor,
                                                 const Expr* new_expr,
                                                 Arena& arena) {
  const Expr* leading = LeadingSuperNewCall(ctor);
  if (leading && !IsSuperNewDefault(leading)) return {leading, false};
  const ClassDecl* decl = info->decl;
  if (!decl->extends_args.empty()) {
    auto* synth = arena.Create<Expr>();
    synth->kind = ExprKind::kCall;
    synth->args = decl->extends_args;
    return {synth, false};
  }
  if (decl->extends_has_default || ChildNewUsesDefaultArg(decl)) {
    return {SynthDefaultExtendsArgs(info->parent, decl, new_expr, arena), true};
  }
  return {};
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
  if (actuals != nullptr) BindFunctionArgs(ctor, actuals, c.ctx, c.arena);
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
    if (actuals != nullptr) WritebackOutputArgs(ctor, actuals, c.ctx, c.arena);
  }
  c.ctx.PopScope();
  c.ctx.PopThis();
  c.ctx.PopMethodClass();
}

static bool IsShallowCopyCall(const Expr* call) {
  return call != nullptr && call->text == "new" && call->lhs != nullptr;
}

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
  ClassObject* copy = src->ShallowCopy(arena);
  const uint64_t kHandle = ctx.AllocateClassObject(copy);
  GetGlobalVpiContext().NoteObjectCreated(*copy);
  return MakeLogic4VecVal(arena, 64, kHandle);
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
  auto* obj = arena.Create<ClassObject>();
  obj->type = info;
  const ClassObject* running = ctx.CurrentThis();
  obj->instance =
      running != nullptr ? running->instance : ctx.ActiveInstancePrefix();
  BindSpecializationTypeParams(obj);
  auto handle = ctx.AllocateClassObject(obj);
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
  return MakeLogic4VecVal(arena, 64, handle);
}

Logic4Vec EvalClassNew(std::string_view class_type, const Expr* new_expr,
                       SimContext& ctx, Arena& arena, SourceLoc loc) {
  if (IsShallowCopyCall(new_expr)) {
    return ShallowCopyOfNewSource(new_expr, ctx, arena);
  }
  const ClassTypeInfo* info = ctx.FindClassType(class_type);
  if (!info) return MakeLogic4VecVal(arena, 64, kNullClassHandle);
  return ConstructObjectOf(info, new_expr, ctx, arena, loc);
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
