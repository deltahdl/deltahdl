#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/block_enums.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/covergroup_instance.h"
#include "simulator/declared_class_key.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/net.h"
#include "simulator/pattern_type_key.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/static_aggregate.h"
#include "simulator/stmt_exec_internal.h"
#include "simulator/stmt_result.h"
#include "simulator/subarray_placement.h"
#include "simulator/sync_variable.h"
#include "simulator/virtual_interface.h"

namespace delta {

static bool DeclaresQueue(const Stmt* stmt) {
  return !stmt->var_unpacked_dims.empty() &&
         IsQueueDim(stmt->var_unpacked_dims[0]);
}

struct ElementQueues {
  const DataType* type = nullptr;
  uint32_t levels = 0;
};

static ElementQueues ElementQueuesOf(const Stmt* stmt, SimContext& ctx) {
  const std::vector<Expr*>& dims = stmt->var_unpacked_dims;
  if (dims.size() >= 2) {
    uint32_t levels = QueueLevelsFrom(dims, 1);
    if (levels == 0) return {};
    return {&stmt->var_decl_type, levels};
  }
  if (dims.size() != 1) return {};
  const ModuleItem* item =
      TypedefItemSeenFrom(stmt->var_decl_type, ctx.CurrentMethodClass(), ctx);
  if (item == nullptr) return {};
  uint32_t levels = QueueLevelsFrom(item->unpacked_dims, 0);
  if (levels == 0) return {};
  return {&item->typedef_type, levels};
}

static std::vector<const Expr*> ElementDimsOf(const Stmt* stmt,
                                              SimContext& ctx) {
  const std::vector<Expr*>& own = stmt->var_unpacked_dims;
  std::vector<const Expr*> dims;
  for (size_t i = 1; i < own.size(); ++i) dims.push_back(own[i]);
  for (ScopedTypedef at = TypedefSeenFrom(
           stmt->var_decl_type, TypeScopeOf(ctx.CurrentMethodClass()), ctx);
       at.item != nullptr;
       at = TypedefSeenFrom(at.item->typedef_type, at.scope, ctx)) {
    dims.insert(dims.end(), at.item->unpacked_dims.begin(),
                at.item->unpacked_dims.end());
  }
  return dims;
}

static std::vector<FixedDimShape> TrailingFixedDims(const Stmt* stmt,
                                                    SimContext& ctx,
                                                    Arena& arena) {
  std::vector<FixedDimShape> fixed;
  for (const Expr* dim_expr : ElementDimsOf(stmt, ctx)) {
    std::optional<FixedDimShape> dim = FixedDimOf(dim_expr, ctx, arena);
    if (!dim) return {};
    fixed.push_back(*dim);
  }
  return fixed;
}

template <typename Holder>
static void MarkFixedElementArray(const Stmt* stmt, Holder* q, SimContext& ctx,
                                  Arena& arena) {
  const std::vector<FixedDimShape> kFixed = TrailingFixedDims(stmt, ctx, arena);
  if (kFixed.empty()) return;
  q->elements_are_queues = true;
  q->nested_queue_levels = static_cast<uint32_t>(kFixed.size() - 1);
  q->element_array_size = kFixed[0].size;
  q->element_array_lo = kFixed[0].lo;
  q->element_array_descending = kFixed[0].descending;
  q->element_inner_dims.assign(kFixed.begin() + 1, kFixed.end());
  q->element_subject = DeclaredElementSubject(
      stmt->var_decl_type, q->elem_width, q->is_signed, ctx, arena);
}

static void MarkElementQueues(const Stmt* stmt, QueueObject* q, SimContext& ctx,
                              Arena& arena) {
  ShapePackedElements(&stmt->var_decl_type, q, ctx, arena);
  q->element_kind = stmt->var_is_param
                        ? ConstantElementKind(stmt->var_decl_type, ctx)
                        : DeclaredElementKind(stmt->var_decl_type, ctx);
  q->dynamic_levels = (DynamicLevelsFrom(stmt->var_unpacked_dims, 0) & 1U) |
                      (DynamicLevelsFrom(ElementDimsOf(stmt, ctx), 0) << 1U);
  MarkFixedElementArray(stmt, q, ctx, arena);
  ElementQueues queues = ElementQueuesOf(stmt, ctx);
  if (queues.type == nullptr) return;
  q->elements_are_queues = true;
  q->nested_queue_levels = queues.levels - 1;
  q->holds_class_handles = !DeclaredClassKey(*queues.type, ctx, arena).empty();
}

static bool CreateBlockQueue(const Stmt* stmt, uint32_t elem_width,
                             SimContext& ctx, Arena& arena) {
  if (!DeclaresQueue(stmt)) return false;
  const auto* dim = stmt->var_unpacked_dims[0];
  int32_t max_size = -1;
  if (dim->rhs) {
    auto bound =
        static_cast<int64_t>(EvalExpr(dim->rhs, ctx, arena).ToUint64());
    if (auto size = QueueBoundMaxSize(bound)) max_size = *size;
  }
  const DataType& type = stmt->var_decl_type;
  auto* q = ctx.CreateQueue(
      stmt->var_name, elem_width, max_size,
      IntegralElementIs4State(type, Is4stateType(type.kind), ctx));
  q->is_signed = DeclaredTypeIsSigned(type, ctx);
  q->holds_class_handles = !DeclaredClassKey(type, ctx, arena).empty();
  MarkElementQueues(stmt, q, ctx, arena);
  return true;
}

static bool CreateBlockAssocArray(const Stmt* stmt, uint32_t elem_width,
                                  SimContext& ctx, Arena& arena) {
  ElementQueues queues = ElementQueuesOf(stmt, ctx);
  const DataType* queue_type = queues.type;
  if (queue_type != &stmt->var_decl_type &&
      stmt->var_unpacked_dims.size() != 1 &&
      TrailingFixedDims(stmt, ctx, arena).empty()) {
    return false;
  }
  const Expr* dim = stmt->var_unpacked_dims.front();
  if (!IsAssocIndexDim(dim, ctx)) return false;
  AssocArrayObject* aa = ctx.CreateAssocArray(
      stmt->var_name, elem_width, IsStringIndexDim(dim, ctx),
      AssocIndexSpec(dim, DeclaredTypeIs4State(stmt->var_decl_type, ctx), ctx));
  aa->is_signed = DeclaredTypeIsSigned(stmt->var_decl_type, ctx);
  const DataTypeKind kKind = stmt->var_is_param
                                 ? AssocConstantKindOf(stmt->var_decl_type, ctx)
                                 : AssocElementKindOf(stmt->var_decl_type, ctx);
  RecordAssocElementType(aa, kKind,
                         DeclaredTypeLayout(stmt->var_decl_type, ctx));
  ShapePackedElements(&stmt->var_decl_type, aa, ctx, arena);
  MarkFixedElementArray(stmt, aa, ctx, arena);
  if (queue_type != nullptr) {
    aa->elements_are_queues = true;
    aa->nested_queue_levels = queues.levels - 1;
    aa->element_dynamic_levels = DynamicLevelsFrom(ElementDimsOf(stmt, ctx), 0);
    aa->element_queue_handles =
        !DeclaredClassKey(*queue_type, ctx, arena).empty();
  }
  return true;
}

static bool CreateBlockDynArray(const Stmt* stmt, uint32_t elem_width,
                                SimContext& ctx, Arena& arena) {
  if (stmt->var_unpacked_dims.empty() || stmt->var_unpacked_dims[0] != nullptr)
    return false;
  const bool kHandles =
      !DeclaredClassKey(stmt->var_decl_type, ctx, arena).empty();
  bool is_4state = ElementStartsAtX(stmt->var_decl_type, kHandles, ctx);
  QueueObject* q = ctx.CreateQueue(stmt->var_name, elem_width, -1, is_4state);
  q->is_signed = DeclaredTypeIsSigned(stmt->var_decl_type, ctx);
  MarkElementQueues(stmt, q, ctx, arena);
  ArrayInfo info;
  info.is_dynamic = true;
  info.elem_width = elem_width;
  info.is_4state = is_4state;
  ctx.RegisterArrayInScope(stmt->var_name, info);
  return true;
}

static void AssignToNamed(std::string_view name, const SourceRange& range,
                          const Expr* value, SimContext& ctx, Arena& arena) {
  auto* target = arena.Create<Expr>();
  target->kind = ExprKind::kIdentifier;
  target->range = range;
  target->text = name;
  auto* assign = arena.Create<Stmt>();
  assign->kind = StmtKind::kBlockingAssign;
  assign->range = range;
  assign->lhs = target;
  assign->rhs = const_cast<Expr*>(value);
  ExecImmediateBlockingAssign(assign, ctx, arena);
}

void AssignDeclAggregateInit(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (stmt->var_init == nullptr || stmt->var_unpacked_dims.empty()) return;
  AssignToNamed(stmt->var_name, stmt->range, stmt->var_init, ctx, arena);
}

QueueObject* QueueAssigned(const QueueObject& like, const Expr* value,
                           SimContext& ctx, Arena& arena) {
  static constexpr std::string_view kStandIn = "array value";
  ctx.PushScope();
  QueueObject* taken =
      ctx.CreateQueue(kStandIn, like.elem_width, -1, like.is_4state);
  *taken = like;
  taken->max_size = -1;
  taken->elements.clear();
  taken->element_ids.clear();
  taken->element_queues.clear();
  taken->element_drives.clear();
  AssignToNamed(kStandIn, value->range, value, ctx, arena);
  ctx.PopScope();
  return taken;
}

void CreateDeclAggregate(const Stmt* stmt, uint32_t elem_width, SimContext& ctx,
                         Arena& arena) {
  if (CreateBlockAssocArray(stmt, elem_width, ctx, arena)) return;
  if (CreateBlockDynArray(stmt, elem_width, ctx, arena)) return;
  if (!CreateBlockQueue(stmt, elem_width, ctx, arena)) {
    CreateBlockArrayElements(stmt, elem_width, ctx, arena);
  }
}

static void KeepStaticLocal(const Stmt* stmt, Variable* var, SimContext& ctx) {
  std::string_view func_name = ctx.CurrentFuncName();
  if (IsEffectivelyStaticLocal(stmt, func_name, ctx))
    ctx.SaveStaticFuncVar(StaticDeclFrame(stmt, func_name, ctx), stmt->var_name,
                          var);
}

void RecordClassParamActuals(std::string_view var_name,
                             std::string_view class_name,
                             const std::vector<DataType>& type_params,
                             SimContext& ctx) {
  if (type_params.empty()) return;
  ctx.RegisterVariableClassTypeParams(var_name, &type_params);
  ClassTypeInfo* generic = ctx.FindClassType(class_name);
  if (generic == nullptr) return;
  ClassTypeInfo* spec =
      SpecializationOf(generic, type_params, ctx, ctx.GetArena());
  if (spec != generic) ctx.SetVariableClassType(var_name, spec->name);
}

void RecordHandleClass(std::string_view name, const DataType& type,
                       std::string_view class_key, SimContext& ctx) {
  if (class_key.empty()) return;
  ctx.SetVariableClassType(name, class_key);
  RecordClassParamActuals(name, class_key, OwnClassActuals(type), ctx);
}

static std::string_view DeclaredHandleKey(const DataType& type, SimContext& ctx,
                                          Arena& arena) {
  constexpr std::string_view kWeakReference = "weak_reference";
  if (type.type_name == kWeakReference) return kWeakReference;
  return DeclaredClassKey(type, ctx, arena);
}

struct KeptLocal {
  Variable* var = nullptr;
  std::string_view frame;
};

static KeptLocal KeptStaticLocal(const Stmt* stmt, SimContext& ctx) {
  std::string_view func_name = ctx.CurrentFuncName();
  if (!IsEffectivelyStaticLocal(stmt, func_name, ctx)) return {};
  std::string_view frame = StaticDeclFrame(stmt, func_name, ctx);
  return {ctx.FindStaticFuncVar(frame, stmt->var_name), frame};
}

static void BindClassHandle(std::string_view name, std::string_view class_type,
                            SimContext& ctx) {
  ctx.SetVariableClassType(name, class_type);
  std::string_view path = BindNamedBlockVariable(name, ctx);
  if (!path.empty()) ctx.SetVariableClassType(path, class_type);
}

static bool TryExecWeakRefVarDecl(const Stmt* stmt, SimContext& ctx,
                                  Arena& arena) {
  if (stmt->var_decl_type.type_name != "weak_reference") return false;
  Variable* var = ctx.CreateLocalVariable(stmt->var_name, 64);
  KeepStaticLocal(stmt, var, ctx);
  BindClassHandle(stmt->var_name, "weak_reference", ctx);
  const Expr* init = stmt->var_init;
  if (init == nullptr) return true;
  const bool kConstructs = init->kind == ExprKind::kCall && init->text == "new";
  var->value = kConstructs ? EvalWeakReferenceNew(init, ctx, arena)
                           : EvalExpr(init, ctx, arena);
  return true;
}

static bool TryReuseKeptStaticLocal(const Stmt* stmt, SimContext& ctx,
                                    Arena& arena) {
  KeptLocal kept = KeptStaticLocal(stmt, ctx);
  if (kept.var == nullptr) return false;
  RestoreStaticLocal(kept.frame, stmt->var_name, kept.var, ctx);
  std::string_view class_key =
      DeclaredHandleKey(stmt->var_decl_type, ctx, arena);
  if (class_key.empty()) {
    BindNamedBlockVariable(stmt->var_name, ctx);
    return true;
  }
  BindClassHandle(stmt->var_name, class_key, ctx);
  RecordClassParamActuals(stmt->var_name, class_key,
                          OwnClassActuals(stmt->var_decl_type), ctx);
  return true;
}

static bool TryExecClassVarDecl(const Stmt* stmt, SimContext& ctx,
                                Arena& arena) {
  if (!stmt->var_unpacked_dims.empty()) return false;
  std::string_view class_type =
      DeclaredClassKey(stmt->var_decl_type, ctx, arena);
  if (class_type.empty()) return false;
  KeepStaticLocal(stmt, ctx.CreateLocalVariable(stmt->var_name, 64), ctx);
  BindClassHandle(stmt->var_name, class_type, ctx);

  RecordClassParamActuals(stmt->var_name, class_type,
                          OwnClassActuals(stmt->var_decl_type), ctx);

  if (!stmt->var_init) return true;

  if (stmt->var_init->kind != ExprKind::kCall ||
      stmt->var_init->text != "new") {
    auto val = EvalExpr(stmt->var_init, ctx, arena);
    auto* var = ctx.FindVariable(stmt->var_name);
    var->value = val;
    return true;
  }

  Logic4Vec handle = NewObjectForVariable(
      stmt->var_name, ctx.GetVariableClassType(stmt->var_name), stmt->var_init,
      ctx, arena);
  ctx.FindVariable(stmt->var_name)->value = handle;
  return true;
}

static void CreateDeclVariable(const Stmt* stmt, uint32_t width, bool is_real,
                               SimContext& ctx, Arena& arena) {
  bool is_signed = DeclaredTypeIsSigned(stmt->var_decl_type, ctx);
  if (width == 0 && DeclaredTypeIsString(stmt->var_decl_type, ctx)) {
    ctx.CreateLocalVariable(stmt->var_name, 0, is_signed);
    ctx.RegisterStringVariable(stmt->var_name);
    CreateDeclAggregate(stmt, 0, ctx, arena);
  } else {
    if (width == 0) width = 32;
    Variable* var = ctx.CreateLocalVariable(stmt->var_name, width, is_signed);
    var->is_real = is_real;
    if (is_real) ctx.RegisterRealVariable(stmt->var_name);
    var->is_event = stmt->var_decl_type.kind == DataTypeKind::kEvent;
    CreateDeclAggregate(stmt, width, ctx, arena);
  }
}

static bool TryReuseExistingDeclVar(const Stmt* stmt,
                                    std::string_view func_name, SimContext& ctx,
                                    Arena& arena) {
  if (IsEffectivelyStaticLocal(stmt, func_name, ctx) ||
      IsAutomaticLocal(*stmt, ctx) ||
      !ctx.InnermostScopeDeclares(stmt->var_name))
    return false;
  RecordHandleClass(stmt->var_name, stmt->var_decl_type,
                    DeclaredHandleKey(stmt->var_decl_type, ctx, arena), ctx);
  return true;
}

static bool DeclIs4State(const DataType& type, const SimContext& ctx) {
  const bool kPackedInPlace = (type.kind == DataTypeKind::kStruct ||
                               type.kind == DataTypeKind::kUnion) &&
                              (type.is_packed || type.is_soft);
  const bool kNamesAnEnum = type.kind == DataTypeKind::kNamed &&
                            ctx.FindEnumType(TypeChainKey(type)) != nullptr;
  if (kPackedInPlace || kNamesAnEnum) return DeclaredTypeIs4State(type, ctx);
  return Is4stateType(DeclaredTypeKind(type, ctx));
}

struct DeclaredObject {
  Variable* var;
  uint32_t declared_width;
  bool is_real;
};

static void InitializeDeclVariable(const Stmt* stmt, const DeclaredObject& obj,
                                   std::string_view func_name, SimContext& ctx,
                                   Arena& arena) {
  Variable* var = obj.var;
  var->is_4state = DeclIs4State(stmt->var_decl_type, ctx);
  if (!var->is_4state) CoerceTo2State(var->value);
  if (var->is_4state && !var->is_virtual_interface && !stmt->var_init &&
      stmt->var_unpacked_dims.empty() && var->value.width > 0) {
    var->value = MakeAllX(arena, var->value.width);
    var->value.is_signed = var->is_signed;
  }
  if (const StructTypeInfo* info = ctx.GetVariableStructType(stmt->var_name);
      info != nullptr && info->is_union)
    MarkUnpackedStructStorage(stmt->var_name, var, false, ctx);
  if (stmt->var_init && stmt->var_unpacked_dims.empty()) {
    const StructTypeInfo* layout = ctx.GetVariableStructType(stmt->var_name);
    Logic4Vec val = EvalTaggedOrPlain(stmt->var_init, layout, ctx, arena);
    if (stmt->var_init->kind == ExprKind::kStreamingConcat && !var->is_string &&
        !obj.is_real) {
      val = FitStreamToTarget(val,
                              {.layout = layout,
                               .width = obj.declared_width,
                               .loc = stmt->var_init->range.start},
                              ctx, arena);
    }
    uint32_t target = obj.is_real ? var->value.width : obj.declared_width;
    val = ConvertRealForKnownLhs(val, obj.is_real, target, arena);
    var->value = val;
    if (!var->is_4state) CoerceTo2State(var->value);
  }

  if (IsEffectivelyStaticLocal(stmt, func_name, ctx)) {
    RetainStaticLocal(StaticDeclFrame(stmt, func_name, ctx), stmt->var_name,
                      var, ctx, arena);
  }
}

static void DeclareEnumConstant(const EnumMemberInfo& m,
                                const EnumTypeInfo& info, SimContext& ctx,
                                Arena& arena) {
  bool is_signed = ctx.FindTypeSigned(info.type_name);
  Variable* var = ctx.CreateLocalVariable(m.name, info.width, is_signed);
  var->is_4state = info.is_4state;
  var->value = MakeLogic4VecVal(arena, info.width, m.value);
  var->value.words[0].bval = m.xz;
  var->value.is_signed = is_signed;
  ctx.SetStorageEnumType(var, info.type_name);
}

void DeclareFormalEnumConstants(const ModuleItem& subroutine, SimContext& ctx,
                                Arena& arena) {
  ForEachFormalEnumMember(
      subroutine, ctx, [&](const EnumMemberInfo& m, const EnumTypeInfo& info) {
        DeclareEnumConstant(m, info, ctx, arena);
      });
}

StmtResult ExecBlockItemDeclImpl(const Stmt* stmt, SimContext& ctx,
                                 Arena& arena) {
  RegisterBlockLet(stmt, ctx);
  ForEachBlockEnumMember(
      stmt, ctx, [&](const EnumMemberInfo& m, const EnumTypeInfo& info) {
        DeclareEnumConstant(m, info, ctx, arena);
      });
  return StmtResult::kDone;
}

const Stmt* DeclareInlineEnumOf(const Stmt* stmt, SimContext& ctx,
                                Arena& arena) {
  const DataType& type = stmt->var_decl_type;
  if (type.kind != DataTypeKind::kEnum && type.struct_members.empty())
    return stmt;
  ExecBlockItemDeclImpl(stmt, ctx, arena);
  if (type.kind != DataTypeKind::kEnum) return stmt;
  const auto& shaped = ctx.ClassTypedefShapedDecls();
  auto it = shaped.find(stmt);
  return it == shaped.end() ? stmt : it->second;
}

static void BindBlockLocalLayout(const Stmt* stmt, uint32_t width,
                                 SimContext& ctx) {
  const DataType& type = stmt->var_decl_type;
  if (type.kind == DataTypeKind::kNamed) {
    BindNamedLayout(stmt->var_name, type, ctx);
  } else if (type.kind == DataTypeKind::kStruct ||
             type.kind == DataTypeKind::kUnion) {
    ctx.SetVariableStructType(
        stmt->var_name, InlineAggregateLayout(type, width, ctx)->type_name);
  }
}

static StmtResult ExecVarDeclBody(const Stmt* stmt, SimContext& ctx,
                                  Arena& arena) {
  stmt = DeclareInlineEnumOf(stmt, ctx, arena);
  stmt = DeclOfRunningTypeParam(stmt, ctx, arena);
  stmt = DeclShapedByTypedef(stmt, ctx, arena);
  stmt = DeclParameterTypedByValue(stmt, ctx, arena);
  if (TryReuseKeptStaticLocal(stmt, ctx, arena)) return StmtResult::kDone;
  auto func_name = ctx.CurrentFuncName();
  if (TryReuseExistingDeclVar(stmt, func_name, ctx, arena))
    return StmtResult::kDone;
  if (TryExecWeakRefVarDecl(stmt, ctx, arena)) return StmtResult::kDone;
  if (TryExecClassVarDecl(stmt, ctx, arena)) return StmtResult::kDone;

  bool is_virtual_interface =
      DeclaresAVirtualInterface(stmt->var_decl_type, ctx);
  std::string_view class_key =
      DeclaredClassKey(stmt->var_decl_type, ctx, arena);
  bool is_class = !class_key.empty();
  uint32_t width = is_virtual_interface || is_class
                       ? 64
                       : DeclaredTypeWidth(stmt->var_decl_type, ctx);
  bool is_real = DeclaredTypeIsReal(stmt->var_decl_type, ctx);
  CreateDeclVariable(stmt, width, is_real, ctx, arena);
  BindBlockLocalLayout(stmt, width, ctx);
  if (stmt->var_init == nullptr)
    ApplyVariableLayoutDefaults(stmt->var_name,
                                ctx.FindVariable(stmt->var_name), ctx, arena);
  RecordVariableEnumType(stmt->var_name, stmt->var_decl_type, ctx);
  if (is_class) ctx.SetVariableClassType(stmt->var_name, class_key);
  auto* var = ctx.FindVariable(stmt->var_name);
  BindNamedBlockVariable(stmt->var_name, ctx);
  var->is_virtual_interface = is_virtual_interface;
  if (is_virtual_interface) var->value = MakeLogic4VecVal(arena, width, 0);
  if (!is_virtual_interface)
    RecordDeclaredRange(stmt->var_decl_type, var, ctx, arena);
  AssignDeclAggregateInit(stmt, ctx, arena);
  InitializeDeclVariable(stmt, {var, width, is_real}, func_name, ctx, arena);
  return StmtResult::kDone;
}

StmtResult ExecVarDeclImpl(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (stmt->kind == StmtKind::kBlockItemDecl)
    return ExecBlockItemDeclImpl(stmt, ctx, arena);
  if (KeptStaticLocal(stmt, ctx).var != nullptr)
    return ExecVarDeclBody(stmt, ctx, arena);
  StmtResult result = ExecVarDeclBody(stmt, ctx, arena);
  if (IsAutomaticLocal(*stmt, ctx)) ctx.NoteAutomaticLocal(stmt->var_name);
  Variable* local = ctx.FindLocalVariable(stmt->var_name);
  CreateSyncObjectForLocal(stmt, local, ctx, arena);
  if (local != nullptr) {
    local->declared_type = &stmt->var_decl_type;
    TryCreateCovergroupLocal(stmt->var_decl_type, stmt->var_init, local, ctx,
                             arena);
  }
  return result;
}

const Expr* DeclareCastValue(const Expr* cast, SimContext& ctx, Arena& arena) {
  const std::string kKey = CastTypeKey(cast, ctx);
  const ArrayTypedefType kType = ArrayTypedefTypeOf(kKey, ctx);
  auto* decl = arena.Create<Stmt>();
  decl->kind = StmtKind::kVarDecl;
  decl->range = cast->range;
  decl->var_is_automatic = true;
  decl->var_name = *arena.Create<std::string>(kKey + " value");
  decl->var_decl_type = *kType.element;
  decl->var_unpacked_dims.reserve(kType.dims.size());
  for (const Expr* dim : kType.dims)
    decl->var_unpacked_dims.push_back(const_cast<Expr*>(dim));
  decl->var_init = const_cast<Expr*>(UnwrapTypedPattern(cast));
  ExecVarDeclImpl(decl, ctx, arena);
  auto* held = arena.Create<Expr>();
  held->kind = ExprKind::kIdentifier;
  held->range = cast->range;
  held->text = decl->var_name;
  return held;
}

}  // namespace delta
