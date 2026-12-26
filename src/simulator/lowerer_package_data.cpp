#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/queue_dim.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_element_shape.h"
#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/block_enums.h"
#include "simulator/class_specialization.h"
#include "simulator/covergroup_instance.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_mailbox.h"
#include "simulator/eval_semaphore.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_package_param.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/sync_objects.h"
#include "simulator/sync_variable.h"
#include "simulator/unit_scope_items.h"
#include "simulator/unit_scopes.h"
#include "simulator/variable.h"
#include "simulator/virtual_interface.h"

namespace delta {

static std::string_view PackageSyncObjectType(const ModuleItem* item,
                                              std::string_view key,
                                              const SimContext& ctx) {
  std::string_view name = item->data_type.type_name;
  if (item->kind != ModuleItemKind::kVarDecl ||
      item->data_type.kind != DataTypeKind::kNamed ||
      !ctx.GetVariableClassType(key).empty())
    return {};
  return name == "semaphore" || name == "mailbox" ? name : std::string_view();
}

static bool PackageItemIsHandle(const ModuleItem* item, std::string_view qname,
                                SimContext& ctx) {
  if (item->kind != ModuleItemKind::kVarDecl) return false;
  return !ctx.GetVariableClassType(qname).empty() ||
         !PackageSyncObjectType(item, qname, ctx).empty();
}

static void ShapePackageVariable(const ModuleItem* item, Variable* var,
                                 std::string_view qname, SimContext& ctx,
                                 Arena& arena) {
  const DataType& type = item->data_type;
  var->is_virtual_interface = DeclaresAVirtualInterface(type, ctx);
  var->is_4state = DeclaredTypeIs4State(type, ctx) &&
                   !var->is_virtual_interface &&
                   !PackageItemIsHandle(item, qname, ctx);
  var->is_signed = DeclaredTypeIsSigned(type, ctx);
  var->value.is_signed = var->is_signed;
  var->is_event = type.kind == DataTypeKind::kEvent;
  if (!var->is_4state)
    var->value = MakeLogic4VecVal(arena, var->value.width, 0);
  if (DeclaredTypeIsString(type, ctx)) ctx.RegisterStringVariable(qname);
  bool is_real = DeclaredTypeIsReal(type, ctx);
  var->is_real = is_real;
  if (is_real) ctx.RegisterRealVariable(qname);
}

static bool DeclaresPackageData(const ModuleItem* item) {
  return item->kind == ModuleItemKind::kVarDecl ||
         item->kind == ModuleItemKind::kParamDecl;
}

constexpr std::string_view kUnitScope = "$unit";

static std::string PackageDataKey(const ModuleItem* item,
                                  std::string_view pkg) {
  return std::string(pkg) + "." + std::string(item->name);
}

static uint32_t PackageDataWidth(const ModuleItem* item, std::string_view qname,
                                 SimContext& ctx) {
  bool is_var = item->kind == ModuleItemKind::kVarDecl;
  uint32_t width = is_var ? DeclaredTypeWidth(item->data_type, ctx)
                          : DeclaredParamStorageWidth(item, ctx);
  if (width != 0) return width;
  return PackageItemIsHandle(item, qname, ctx) ? 64 : 32;
}

static int32_t PackageQueueMaxSize(const Expr* dim, std::string_view pkg,
                                   SimContext& ctx, Arena& arena) {
  if (dim->rhs == nullptr) return -1;
  ctx.PushScope(pkg);
  auto bound = static_cast<int64_t>(EvalExpr(dim->rhs, ctx, arena).ToUint64());
  ctx.PopScope();
  std::optional<int32_t> size = QueueBoundMaxSize(bound);
  return size ? *size : -1;
}

static std::optional<RtlirUnpackedDim> PackageArrayDim(
    const Expr* dim, const ScopeMap* constants, SimContext& ctx, Arena& arena) {
  auto eval = [&](const Expr* e) {
    if (constants != nullptr) {
      if (std::optional<int64_t> folded = ConstEvalInt(e, *constants))
        return *folded;
    }
    return static_cast<int64_t>(EvalExpr(e, ctx, arena).ToUint64());
  };
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon)
    return RtlirUnpackedDim{eval(dim->lhs), eval(dim->rhs)};
  int64_t size = eval(dim);
  if (size <= 0) return std::nullopt;
  return RtlirUnpackedDim{0, size - 1};
}

static Expr* WithPackageHead(const Expr& dim, std::string_view pkg,
                             Arena& arena) {
  auto* own = arena.Create<Expr>(dim);
  if (own->kind == ExprKind::kIdentifier) {
    own->scope_prefix = pkg;
  } else {
    own->lhs = WithPackageHead(*dim.lhs, pkg, arena);
  }
  return own;
}

static const Expr* PackageScopedIndexDim(const Expr* dim, std::string_view pkg,
                                         SimContext& ctx, Arena& arena) {
  const Expr* head = dim;
  while (head->kind == ExprKind::kMemberAccess && head->is_scope_resolution)
    head = head->lhs;
  if (head->kind != ExprKind::kIdentifier || !head->scope_prefix.empty() ||
      IsAssocIndexDim(dim, ctx))
    return dim;
  Expr* own = WithPackageHead(*dim, pkg, arena);
  return IsAssocIndexDim(own, ctx) ? own : dim;
}

static const Expr* PackageIndexDim(const Expr* dim, std::string_view pkg,
                                   SimContext& ctx, Arena& arena) {
  if (dim != nullptr && dim->kind == ExprKind::kMemberAccess &&
      dim->is_scope_resolution)
    return PackageScopedIndexDim(dim, pkg, ctx, arena);
  if (dim == nullptr || dim->kind != ExprKind::kIdentifier) return dim;
  std::string scoped = std::string(pkg) + "::" + std::string(dim->text);
  if (ctx.FindTypeWidth(scoped) == 0 &&
      ctx.FindTypeKind(scoped) == DataTypeKind::kNamed)
    return dim;
  auto* own = arena.Create<Expr>(*dim);
  own->text = *arena.Create<std::string>(std::move(scoped));
  return own;
}

static bool IsVariableSizeDim(const Expr* dim) {
  return dim == nullptr || IsQueueDim(dim);
}

static bool FoldPackageArrayDims(const ModuleItem* item, std::string_view pkg,
                                 RtlirVariable& var, SimContext& ctx,
                                 Arena& arena) {
  const ScopeMap* constants =
      UnitScopes::IsUnitScope(pkg) ? ctx.Units().Constants() : nullptr;
  const std::vector<Expr*>& dims = item->unpacked_dims;
  const size_t kFixed = static_cast<size_t>(
      std::ranges::find_if(dims, IsVariableSizeDim) - dims.begin());
  ctx.PushScope(pkg);
  bool folded = true;
  for (size_t i = 0; i < kFixed; ++i) {
    std::optional<RtlirUnpackedDim> bounds =
        PackageArrayDim(dims[i], constants, ctx, arena);
    if (!bounds) {
      folded = false;
      break;
    }
    var.unpacked_dims.push_back(*bounds);
    var.unpacked_dim_sizes.push_back(bounds->Size());
  }
  if (folded && kFixed < dims.size()) {
    ShapeElementsOfDims(std::span<const Expr* const>(dims.data() + kFixed - 1,
                                                     dims.size() - kFixed + 1),
                        QueueLevelsFrom(dims, kFixed), var, ctx, arena);
  }
  ctx.PopScope();
  if (!folded) return false;
  const RtlirUnpackedDim& outer = var.unpacked_dims.front();
  var.unpacked_lo = outer.Low();
  var.unpacked_size = outer.Size();
  var.is_descending = outer.left > outer.right;
  var.num_unpacked_dims = static_cast<uint32_t>(item->unpacked_dims.size());
  return true;
}

static std::optional<RtlirFixedDim> PackageFixedDim(const Expr* dim,
                                                    SimContext& ctx,
                                                    Arena& arena) {
  if (dim == nullptr || IsQueueDim(dim) || IsAssocIndexDim(dim, ctx))
    return std::nullopt;
  return PackageArrayDim(dim, nullptr, ctx, arena)
      .transform([](const RtlirUnpackedDim& bounds) {
        return RtlirFixedDim{bounds.Size(), bounds.Low(),
                             bounds.left > bounds.right};
      });
}

static void ShapeFixedElement(const std::vector<RtlirFixedDim>& fixed,
                              RtlirVariable& var) {
  var.elements_are_queues = true;
  var.element.array_size = fixed.front().size;
  var.element.array_lo = fixed.front().lo;
  var.element.array_descending = fixed.front().descending;
  var.element.inner_array_dims.assign(fixed.begin() + 1, fixed.end());
  var.element.nested_queue_levels =
      static_cast<uint32_t>(var.element.inner_array_dims.size());
}

static RtlirAssocIndex PackageAssocIndex(const Expr* dim, SimContext& ctx) {
  const AssocArraySpec kSpec = AssocIndexSpec(dim, false, ctx);
  return RtlirAssocIndex{IsStringIndexDim(dim, ctx), kSpec.is_wildcard,
                         kSpec.is_index_signed,      kSpec.index_width,
                         kSpec.index_class,          kSpec.index_type_name};
}

void ShapeElementsOfDims(std::span<const Expr* const> dims,
                         uint32_t queue_levels, RtlirVariable& var,
                         SimContext& ctx, Arena& arena) {
  var.element.dynamic_levels = DynamicLevelsFrom(dims, 1);
  std::vector<RtlirFixedDim> fixed;
  for (size_t i = 1; i < dims.size(); ++i) {
    std::optional<RtlirFixedDim> dim = PackageFixedDim(dims[i], ctx, arena);
    if (!dim) break;
    fixed.push_back(*dim);
  }
  if (fixed.size() == dims.size() - 1) {
    ShapeFixedElement(fixed, var);
    return;
  }
  if (IsAssocIndexDim(dims[1], ctx)) {
    var.element.assoc_index = PackageAssocIndex(dims[1], ctx);
    return;
  }
  var.elements_are_queues = queue_levels > 0;
  var.element.nested_queue_levels = std::max(queue_levels, 1U) - 1;
}

static bool ShapePackageElements(const ModuleItem* item, std::string_view pkg,
                                 RtlirVariable& var, SimContext& ctx,
                                 Arena& arena) {
  std::vector<const Expr*> dims;
  dims.reserve(item->unpacked_dims.size());
  for (const Expr* dim : item->unpacked_dims)
    dims.push_back(PackageIndexDim(dim, pkg, ctx, arena));
  for (ScopedTypedef at = TypedefSeenFrom(
           item->data_type, {.cls = nullptr, .package = pkg}, ctx);
       at.item != nullptr;
       at = TypedefSeenFrom(at.item->typedef_type, at.scope, ctx)) {
    for (const Expr* dim : at.item->unpacked_dims)
      dims.push_back(PackageIndexDim(dim, at.scope.package, ctx, arena));
  }
  if (dims.size() < 2) return false;
  ShapeElementsOfDims(dims, QueueLevelsFrom(item->unpacked_dims, 1), var, ctx,
                      arena);
  var.is_signed = DeclaredTypeIsSigned(item->data_type, ctx);
  var.dtype = &item->data_type;
  var.written_type = &item->data_type;
  var.elem_type_kind = item->data_type.kind;
  return true;
}

static std::optional<RtlirVariable> PackageArrayShape(const ModuleItem* item,
                                                      std::string_view pkg,
                                                      const Expr* init,
                                                      SimContext& ctx,
                                                      Arena& arena) {
  const DataType& type = item->data_type;
  RtlirVariable var;
  var.name = item->name;
  var.width = PackageDataWidth(item, PackageDataKey(item, pkg), ctx);
  var.is_4state = DeclaredTypeIs4State(type, ctx);
  var.is_signed = DeclaredTypeIsSigned(type, ctx);
  var.is_string = DeclaredTypeIsString(type, ctx);
  var.is_real = DeclaredTypeIsReal(type, ctx);
  var.is_event = type.kind == DataTypeKind::kEvent;
  var.init_expr = init;
  var.dtype = &type;
  var.elem_type_kind = type.kind;
  var.element.type_is_unpacked_array = type.names_unpacked_array;
  if (!FoldPackageArrayDims(item, pkg, var, ctx, arena)) return std::nullopt;
  return var;
}

static ElementKind PackageElementKind(const ModuleItem& item, SimContext& ctx) {
  return item.kind == ModuleItemKind::kVarDecl
             ? DeclaredElementKind(item.data_type, ctx)
             : ConstantElementKind(item.data_type, ctx);
}

static void CreatePackageArray(const ModuleItem* item, std::string_view pkg,
                               std::string_view qname, SimContext& ctx,
                               Arena& arena) {
  std::optional<RtlirVariable> var =
      PackageArrayShape(item, pkg, nullptr, ctx, arena);
  if (!var) return;
  ctx.PushScope(pkg);
  CreateArrayElements(qname, *var, ctx, arena);
  ctx.PopScope();
  if (var->elements_are_queues)
    CreateFixedElementQueues(qname, *var, PackageElementKind(*item, ctx), ctx,
                             arena);
}

static uint32_t PackageElementWidth(const ModuleItem* item,
                                    std::string_view qname, SimContext& ctx) {
  if (DeclaredTypeIsString(item->data_type, ctx)) return 0;
  return item->data_type.kind == DataTypeKind::kEvent
             ? kEventMemberHandleWidth
             : PackageDataWidth(item, qname, ctx);
}

static QueueObject* CreatePackageDynArray(std::string_view qname,
                                          uint32_t width, bool is_4state,
                                          bool is_signed, SimContext& ctx) {
  QueueObject* q = ctx.CreateQueue(qname, width, -1, is_4state);
  q->is_signed = is_signed;
  q->dynamic_levels = 1;
  ArrayInfo info;
  info.is_dynamic = true;
  info.elem_width = width;
  info.is_4state = is_4state;
  ctx.RegisterArray(qname, info);
  return q;
}

static void CreatePackageAggregate(const ModuleItem* item, std::string_view pkg,
                                   std::string_view qname, SimContext& ctx,
                                   Arena& arena) {
  if (item->unpacked_dims.empty()) return;
  const Expr* dim =
      PackageIndexDim(item->unpacked_dims.front(), pkg, ctx, arena);
  uint32_t width = PackageElementWidth(item, qname, ctx);
  const bool kEvents = item->data_type.kind == DataTypeKind::kEvent;
  bool is_4state = DeclaredTypeIs4State(item->data_type, ctx);
  bool is_signed = DeclaredTypeIsSigned(item->data_type, ctx);
  const bool kHandles = !ctx.GetVariableClassType(qname).empty();
  const bool kStartsAtX = ElementStartsAtX(item->data_type, kHandles, ctx);
  if (dim == nullptr) {
    CreatePackageDynArray(qname, width, kStartsAtX, is_signed, ctx)
        ->holds_events = kEvents;
  } else if (IsQueueDim(dim)) {
    QueueObject* q = ctx.CreateQueue(
        qname, width, PackageQueueMaxSize(dim, pkg, ctx, arena), kStartsAtX);
    q->is_signed = is_signed;
    q->holds_events = kEvents;
    q->holds_class_handles = kHandles;
  } else if (IsAssocIndexDim(dim, ctx)) {
    AssocArrayObject* aa =
        ctx.CreateAssocArray(qname, width, IsStringIndexDim(dim, ctx),
                             AssocIndexSpec(dim, is_4state, ctx));
    aa->is_signed = is_signed;
  } else {
    CreatePackageArray(item, pkg, qname, ctx, arena);
  }
}

static void CreatePackageSyncObject(std::string_view type,
                                    std::string_view qname, SimContext& ctx) {
  if (type == "semaphore") ctx.CreateSemaphore(qname, 0);
  if (type == "mailbox") ctx.CreateMailbox(qname, 0);
}

static bool InitPackageSyncObject(const ModuleItem* item, std::string_view key,
                                  SimContext& ctx, Arena& arena) {
  std::string_view type = PackageSyncObjectType(item, key, ctx);
  if (type.empty()) return false;
  const Expr* init = item->init_expr;
  if (init->kind != ExprKind::kCall || init->text != "new") return true;
  if (type == "semaphore") {
    if (SemaphoreObject* sem = ctx.FindSemaphore(key))
      sem->key_count = SemaphoreKeyArg(init, ctx, arena, 0);
  } else if (MailboxObject* mbx = ctx.FindMailbox(key)) {
    mbx->Build(MailboxBoundArg(init, ctx, arena));
  }
  HoldSyncVariable(key, ctx);
  return true;
}

static void CarryUnitClassRecord(const ModuleItem* item, std::string_view qname,
                                 SimContext& ctx) {
  std::string_view cls = ctx.GetVariableClassType(item->name);
  if (cls.empty()) return;
  ctx.SetVariableClassType(qname, cls);
  RecordClassParamActuals(
      qname, cls,
      OwnClassActuals(DeclaredThroughTypedefs(item->data_type, {}, ctx)), ctx);
}

static void RegisterPackageDataLayout(const ModuleItem* item,
                                      std::string_view pkg,
                                      std::string_view qname, SimContext& ctx,
                                      Arena& arena) {
  const DataType& type = item->data_type;
  if (!type.struct_members.empty()) {
    RegisterAggregateLayout(qname, &type, PackageDataWidth(item, qname, ctx),
                            ctx, arena);
    return;
  }
  if (type.kind != DataTypeKind::kNamed) return;
  std::string scoped =
      std::string(type.scope_name.empty() ? pkg : type.scope_name) +
      "::" + std::string(type.type_name);
  const StructTypeInfo* info = ctx.FindStructType(scoped);
  if (info == nullptr) info = ctx.FindStructType(type.type_name);
  if (info != nullptr) ctx.SetVariableStructType(qname, info->type_name);
}

static void RegisterPackageDataEnumType(const ModuleItem* item,
                                        std::string_view pkg,
                                        std::string_view qname,
                                        SimContext& ctx) {
  const DataType& type = item->data_type;
  if (type.kind == DataTypeKind::kEnum) {
    const EnumTypeInfo* written = ctx.FindEnumType(WrittenEnumKey(type));
    if (written != nullptr) ctx.SetVariableEnumType(qname, written->type_name);
    return;
  }
  if (type.kind != DataTypeKind::kNamed) return;
  std::string scoped =
      std::string(type.scope_name.empty() ? pkg : type.scope_name) +
      "::" + std::string(type.type_name);
  const EnumTypeInfo* info = ctx.FindEnumType(scoped);
  if (info == nullptr) info = ctx.FindEnumType(type.type_name);
  if (info != nullptr) ctx.SetVariableEnumType(qname, info->type_name);
}

static std::string_view CreatePackageDataItem(const ModuleItem* item,
                                              std::string_view pkg,
                                              SimContext& ctx, Arena& arena) {
  if (!DeclaresPackageData(item)) return {};
  item = WithPackageOwnType(item, pkg, ctx, arena);
  auto* qname = arena.Create<std::string>(PackageDataKey(item, pkg));
  if (UnitScopes::IsUnitScope(pkg)) CarryUnitClassRecord(item, *qname, ctx);
  auto* var = ctx.CreateVariable(*qname, PackageDataWidth(item, *qname, ctx));
  var->declared_type = &item->data_type;
  if (!UnitScopes::IsUnitScope(pkg)) {
    auto* scope = arena.Create<std::string>(std::string(pkg) + "::");
    var->declared_scope = *scope;
  }
  RegisterPackageDataEnumType(item, pkg, *qname, ctx);
  ShapePackageVariable(item, var, *qname, ctx, arena);
  if (item->kind != ModuleItemKind::kVarDecl) {
    ctx.Vcd().MarkVcdParameter(*qname);
    RegisterPackageDataLayout(item, pkg, *qname, ctx, arena);
    CreatePackageAggregate(item, pkg, *qname, ctx, arena);
    return *qname;
  }
  RegisterPackageDataLayout(item, pkg, *qname, ctx, arena);
  RecordPackageVcdKind(item, *var, *qname, ctx);
  if (item->init_expr == nullptr)
    ApplyVariableLayoutDefaults(*qname, var, ctx, arena);
  std::string_view sync_type = PackageSyncObjectType(item, *qname, ctx);
  if (!sync_type.empty()) {
    CreatePackageSyncObject(sync_type, *qname, ctx);
    return *qname;
  }
  CreatePackageAggregate(item, pkg, *qname, ctx, arena);
  return *qname;
}

void CreatePackageDataVariables(const RtlirDesign* design, SimContext& ctx,
                                Arena& arena) {
  for (auto* pkg : design->packages) {
    ctx.Vcd().MarkVcdPackage(pkg->name);
    for (auto* item : pkg->items)
      CreatePackageDataItem(item, pkg->name, ctx, arena);
  }
}

static void BindUnitImportConstants(const ImportItem& imp,
                                    const ScopeMap& unit_constants,
                                    ScopeMap& seen) {
  const std::string kPrefix = std::string(imp.package_name) + ".";
  for (const auto& [kKey, kValue] : unit_constants) {
    if (!kKey.starts_with(kPrefix)) continue;
    const std::string_view kName = kKey.substr(kPrefix.size());
    if (imp.is_wildcard || kName == imp.item_name) seen.emplace(kName, kValue);
  }
}

void CreateUnitDataVariables(const RtlirDesign* design, SimContext& ctx,
                             Arena& arena) {
  const ScopeMap* unit_constants = ctx.Units().Constants();
  ForEachUnitScope(
      design, arena, [&](const CompilationUnit& unit, std::string_view scope) {
        ConstFuncUnitGuard unit_functions(&unit);
        ScopeMap seen = *unit_constants;
        ctx.Units().SetConstants(&seen);
        for (auto* item : unit.cu_items) {
          if (item->kind == ModuleItemKind::kImportDecl)
            BindUnitImportConstants(item->import_item, *unit_constants, seen);
          CreatePackageDataItem(item, scope, ctx, arena);
        }
        ctx.Units().SetConstants(unit_constants);
      });
}

static void AliasUnitItem(std::string_view key, std::string_view qname,
                          const ModuleItem& item, SimContext& ctx,
                          Arena& arena) {
  ctx.AliasVariable(key, qname);
  if (item.kind == ModuleItemKind::kNetDecl) ctx.AliasNet(key, qname);
  AliasVariableKinds(key, qname, ctx, arena);
}

void AliasUnitDataItems(const RtlirDesign* design, const RtlirModule* mod,
                        std::string_view inst_prefix, SimContext& ctx,
                        Arena& arena) {
  const CompilationUnit* unit =
      mod->unit_index < 0
          ? design->compilation_unit
          : design->compilation_units[static_cast<size_t>(mod->unit_index)];
  const std::string kScope = UnitScopes::ScopeName(mod->unit_index);
  const std::string kPrefixed =
      std::string(inst_prefix) + std::string(kUnitScope) + ".";
  for (const auto* item : unit->cu_items) {
    if (item->kind != ModuleItemKind::kNetDecl && !DeclaresPackageData(item))
      continue;
    const std::string kQname = PackageDataKey(item, kScope);
    if (mod->unit_index >= 0) {
      AliasUnitItem(
          *arena.Create<std::string>(kPrefixed + std::string(item->name)),
          kQname, *item, ctx, arena);
    }
    if (ModuleDeclaresName(mod, item->name) ||
        EnclosingDeclHoldsVariable(inst_prefix, item->name, ctx))
      continue;
    std::string key = std::string(inst_prefix) + std::string(item->name);
    if (ctx.GetVariables().count(key) != 0) continue;
    std::string_view stored = *arena.Create<std::string>(key);
    AliasUnitItem(stored, kQname, *item, ctx, arena);
    ctx.RegisterImportedName(stored);
  }
}

static bool InitPackageAggregate(const Expr* init, std::string_view key,
                                 SimContext& ctx, Arena& arena) {
  if (QueueObject* q = ctx.FindQueue(key)) {
    InitQueueFromDeclInit(q, init, ctx, arena);
    return true;
  }
  if (AssocArrayObject* aa = ctx.FindAssocArray(key)) {
    InitAssocFromDeclInit(init, aa, ctx, arena);
    return true;
  }
  return false;
}

static bool InitPackageArray(const ModuleItem* item, std::string_view pkg,
                             std::string_view key, SimContext& ctx,
                             Arena& arena) {
  if (ctx.FindArrayInfo(key) == nullptr || ctx.FindQueue(key) != nullptr)
    return false;
  std::optional<RtlirVariable> var =
      PackageArrayShape(item, pkg, item->init_expr, ctx, arena);
  if (var) InitArrayElements(key, *var, ctx, arena);
  return true;
}

static bool IsNewCall(const Expr* e) {
  return e != nullptr && e->kind == ExprKind::kCall && e->text == "new";
}

static bool IsClassNewInit(const ModuleItem* item, std::string_view key,
                           SimContext& ctx) {
  return IsNewCall(item->init_expr) && !ctx.GetVariableClassType(key).empty();
}

static void InitPackageCarrier(const Expr* init, std::string_view key,
                               Variable* var, SimContext& ctx, Arena& arena) {
  const StructTypeInfo* sinfo = ctx.GetVariableStructType(key);
  const Expr* pattern = UnwrapTypedPattern(init);
  if (sinfo != nullptr && pattern->kind == ExprKind::kAssignmentPattern) {
    var->value = EvalStructPatternValue(pattern, sinfo, ctx, arena);
    return;
  }
  const uint32_t kWidth = var->value.width;
  bool sized = !var->is_real && !var->is_event && !ctx.IsStringVariable(key);
  Logic4Vec value = EvalExpr(init, ctx, arena, sized ? kWidth : 0);
  if (var->is_real) value = ConvertRealForKnownLhs(value, true, kWidth, arena);
  var->value = sized ? HeldAtWidth(value, kWidth, *var, arena) : value;
  if (init->kind != ExprKind::kTagged || init->rhs == nullptr) return;
  ctx.SetVariableTag(*arena.Create<std::string>(std::string(key)),
                     init->rhs->text);
}

static void InitPackageDataItem(const ModuleItem* item, std::string_view pkg,
                                SimContext& ctx, Arena& arena) {
  if (!DeclaresPackageData(item) || item->init_expr == nullptr) return;
  std::string key = PackageDataKey(item, pkg);
  if (InitPackageSyncObject(item, key, ctx, arena)) return;
  if (IsClassNewInit(item, key, ctx)) return;
  if (InitPackageArray(item, pkg, key, ctx, arena)) return;
  if (InitPackageAggregate(item->init_expr, key, ctx, arena)) return;
  if (IsNewCall(item->init_expr)) return;
  const auto& variables = ctx.GetVariables();
  auto found = variables.find(key);
  if (found == variables.end()) return;
  if (item->kind == ModuleItemKind::kParamDecl &&
      ctx.GetVariableStructType(key) == nullptr) {
    InitPackageParam(WithPackageOwnType(item, pkg, ctx, arena), found->second,
                     ctx, arena);
    return;
  }
  InitPackageCarrier(item->init_expr, key, found->second, ctx, arena);
}

static void ShareElementShape(const ModuleItem& item, std::string_view key,
                              const Variable* var, SimContext& ctx) {
  if (QueueObject* q = ctx.FindQueue(key)) {
    q->element_shape = var;
    q->element_kind = PackageElementKind(item, ctx);
  }
  AssocArrayObject* aa = ctx.FindAssocArray(key);
  if (aa == nullptr) return;
  aa->element_shape = var;
  const DataTypeKind kKind = item.kind == ModuleItemKind::kVarDecl
                                 ? AssocElementKindOf(item.data_type, ctx)
                                 : AssocConstantKindOf(item.data_type, ctx);
  RecordAssocElementType(aa, kKind, ctx.GetVariableStructType(key));
}

static void RecordPackageDataRange(const ModuleItem* item, std::string_view pkg,
                                   SimContext& ctx, Arena& arena) {
  if (!DeclaresPackageData(item)) return;
  const std::string kKey = PackageDataKey(item, pkg);
  Variable* var = ctx.FindVariable(kKey);
  const ModuleItem* typed = WithPackageOwnType(item, pkg, ctx, arena);
  RecordPackedRange(&typed->data_type, var, ctx, arena);
  ShareElementShape(*typed, kKey, var, ctx);
}

static bool IsRunningVectorTypedef(const ModuleItem* item) {
  if (item->kind != ModuleItemKind::kTypedef) return false;
  const DataType& type = item->typedef_type;
  return type.packed_dim_left != nullptr && type.kind != DataTypeKind::kNamed &&
         type.kind != DataTypeKind::kStruct &&
         type.kind != DataTypeKind::kUnion &&
         type.kind != DataTypeKind::kEnum && PackedDimProduct(type) == 0;
}

static void FitScopeTypedefWidth(const ModuleItem* item, std::string_view pkg,
                                 SimContext& ctx, Arena& arena) {
  if (!IsRunningVectorTypedef(item)) return;
  auto* key = arena.Create<std::string>(std::string(pkg) +
                                        "::" + std::string(item->name));
  if (ctx.FindTypeKind(*key) == DataTypeKind::kNamed) *key = item->name;
  uint32_t width = DeclaredTypeWidth(item->typedef_type, ctx);
  if (width != 0) ctx.RegisterTypeWidth(*key, width);
}

static void RefitVariableValue(Variable* var, uint32_t width, Arena& arena) {
  var->value = MakeLogic4Vec(arena, width);
  if (var->is_4state) FillWithX(var->value);
  var->value.is_signed = var->is_signed;
}

static void RefitPackageAggregate(std::string_view key, uint32_t width,
                                  SimContext& ctx, Arena& arena) {
  if (QueueObject* q = ctx.FindQueue(key)) q->elem_width = width;
  if (AssocArrayObject* aa = ctx.FindAssocArray(key)) aa->elem_width = width;
  ArrayInfo* info = ctx.FindArrayInfo(key);
  if (info == nullptr) return;
  info->elem_width = width;
  if (info->is_dynamic) return;
  std::vector<std::string> suffixes;
  CollectElementSuffixes(*info, 0, "", suffixes);
  for (const std::string& suffix : suffixes) {
    if (Variable* elem = ctx.FindVariable(std::string(key) + suffix))
      RefitVariableValue(elem, width, arena);
  }
}

static void FitPackageDataWidth(const ModuleItem* item, std::string_view pkg,
                                SimContext& ctx, Arena& arena) {
  if (item->kind != ModuleItemKind::kVarDecl) return;
  std::string key = PackageDataKey(item, pkg);
  Variable* var = ctx.FindVariable(key);
  uint32_t width =
      PackageDataWidth(WithPackageOwnType(item, pkg, ctx, arena), key, ctx);
  if (width == var->value.width) return;
  RefitVariableValue(var, width, arena);
  RefitPackageAggregate(key, width, ctx, arena);
}

static void CreateArraySizedByAnEarlierItem(const ModuleItem* item,
                                            std::string_view pkg,
                                            SimContext& ctx, Arena& arena) {
  if (!DeclaresPackageData(item) || item->unpacked_dims.empty()) return;
  const Expr* dim =
      PackageIndexDim(item->unpacked_dims.front(), pkg, ctx, arena);
  if (dim == nullptr || IsQueueDim(dim) || IsAssocIndexDim(dim, ctx)) return;
  std::string key = PackageDataKey(item, pkg);
  if (ctx.FindArrayInfo(key) != nullptr) return;
  CreatePackageArray(WithPackageOwnType(item, pkg, ctx, arena), pkg,
                     *arena.Create<std::string>(std::move(key)), ctx, arena);
}

static void ShapePackageAggregateElements(const ModuleItem* item,
                                          std::string_view pkg, SimContext& ctx,
                                          Arena& arena) {
  if (!DeclaresPackageData(item) || item->unpacked_dims.empty()) return;
  RtlirVariable elements;
  if (!ShapePackageElements(WithPackageOwnType(item, pkg, ctx, arena), pkg,
                            elements, ctx, arena))
    return;
  std::string key = PackageDataKey(item, pkg);
  if (QueueObject* q = ctx.FindQueue(key)) {
    elements.width = q->elem_width;
    ShapeQueueElements(q, elements, ctx, arena);
  } else if (AssocArrayObject* aa = ctx.FindAssocArray(key)) {
    elements.width = aa->elem_width;
    ShapeAssocElements(aa, elements, ctx, arena);
  }
}

static void InitScopeDataItems(const std::vector<ModuleItem*>& items,
                               std::string_view pkg, SimContext& ctx,
                               Arena& arena) {
  ctx.PushScope(pkg);
  for (auto* item : items) {
    FitScopeTypedefWidth(item, pkg, ctx, arena);
    FitPackageDataWidth(item, pkg, ctx, arena);
    RecordPackageDataRange(item, pkg, ctx, arena);
    CreateArraySizedByAnEarlierItem(item, pkg, ctx, arena);
    ShapePackageAggregateElements(item, pkg, ctx, arena);
    if (item->kind != ModuleItemKind::kVarDecl)
      InitPackageDataItem(item, pkg, ctx, arena);
  }
  for (auto* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl)
      InitPackageDataItem(item, pkg, ctx, arena);
  }
  ctx.PopScope();
}

void InitPackageDataVariables(const RtlirDesign* design, SimContext& ctx,
                              Arena& arena) {
  for (auto* pkg : design->packages)
    InitScopeDataItems(pkg->items, pkg->name, ctx, arena);
}

void InitUnitDataVariables(const RtlirDesign* design, SimContext& ctx,
                           Arena& arena) {
  ForEachUnitScope(design, arena,
                   [&](const CompilationUnit& unit, std::string_view scope) {
                     InitScopeDataItems(unit.cu_items, scope, ctx, arena);
                   });
}

static void ConstructClassNewInit(const ModuleItem* item, std::string_view pkg,
                                  SimContext& ctx, Arena& arena) {
  if (item->kind != ModuleItemKind::kVarDecl) return;
  std::string key = PackageDataKey(item, pkg);
  if (!IsClassNewInit(item, key, ctx)) return;
  std::string_view cls = ctx.GetVariableClassType(key);
  const auto& variables = ctx.GetVariables();
  auto found = variables.find(key);
  if (found == variables.end()) return;
  const Expr* init = item->init_expr;
  if (cls == "weak_reference") {
    found->second->value = EvalWeakReferenceNew(init, ctx, arena);
    return;
  }
  if (ctx.FindClassType(cls) == nullptr) return;
  found->second->value = NewObjectForVariable(key, cls, init, ctx, arena);
}

static void RecordVariableSpecialization(const ModuleItem* item,
                                         std::string_view pkg,
                                         std::string_view variable,
                                         SimContext& ctx) {
  std::string_view cls = ctx.GetVariableClassType(variable);
  if (cls.empty()) return;
  RecordClassParamActuals(
      variable, cls,
      OwnClassActuals(DeclaredThroughTypedefs(item->data_type, pkg, ctx)), ctx);
}

static void RecordDataSpecialization(const ModuleItem* item,
                                     std::string_view pkg, SimContext& ctx,
                                     Arena& arena) {
  if (item->kind != ModuleItemKind::kVarDecl) return;
  RecordVariableSpecialization(
      item, pkg, *arena.Create<std::string>(PackageDataKey(item, pkg)), ctx);
  if (UnitScopes::IsUnitScope(pkg))
    RecordVariableSpecialization(item, pkg, item->name, ctx);
}

static void ConstructScopeClassInits(const std::vector<ModuleItem*>& items,
                                     std::string_view pkg, SimContext& ctx,
                                     Arena& arena) {
  ctx.PushScope(pkg);
  for (auto* item : items) RecordDataSpecialization(item, pkg, ctx, arena);
  for (auto* item : items) {
    ConstructClassNewInit(item, pkg, ctx, arena);
    ConstructScopeCovergroup(*item, pkg, ctx, arena);
  }
  ctx.PopScope();
}

void ConstructDataClassInitializers(const RtlirDesign* design, SimContext& ctx,
                                    Arena& arena) {
  for (auto* pkg : design->packages)
    ConstructScopeClassInits(pkg->items, pkg->name, ctx, arena);
  ForEachUnitScope(design, arena,
                   [&](const CompilationUnit& unit, std::string_view scope) {
                     ConstructScopeClassInits(unit.cu_items, scope, ctx, arena);
                   });
}

}  // namespace delta
