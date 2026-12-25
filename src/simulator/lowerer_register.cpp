#include "simulator/lowerer_register.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/design_scopes.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/contassign_delay.h"
#include "simulator/covergroup_instance.h"
#include "simulator/dpi_export.h"
#include "simulator/dpi_formal_type.h"
#include "simulator/dpi_runtime.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/expr_walk.h"
#include "simulator/lowerer.h"
#include "simulator/net.h"
#include "simulator/nettype_resolution.h"
#include "simulator/sequence_monitor.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/staged_packed_dims.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/stmt_exec.h"
#include "simulator/unit_scope_items.h"
#include "simulator/variable.h"

namespace delta {

static std::optional<PackedRange> PackedElementRange(const DataType& dt,
                                                     SimContext& ctx,
                                                     Arena& arena) {
  if (dt.kind == DataTypeKind::kNamed) return ctx.FindTypeRange(dt.type_name);
  if (dt.kind != DataTypeKind::kEnum || dt.packed_dim_left == nullptr) {
    return std::nullopt;
  }
  return PackedRange{
      SelectBoundValue(EvalExpr(dt.packed_dim_left, ctx, arena)),
      SelectBoundValue(EvalExpr(dt.packed_dim_right, ctx, arena))};
}

static std::vector<PackedRange> PackedElementDims(const StagedType& behind,
                                                  uint32_t named,
                                                  SimContext& ctx,
                                                  Arena& arena) {
  const DataType& dt = *behind.type;
  if (dt.kind == DataTypeKind::kNamed) {
    std::vector<PackedRange> staged =
        NamedTypePackedDims({.scope = dt.scope_name,
                             .name = dt.type_name,
                             .outer_scope = behind.scope},
                            ctx, arena);
    if (PackedDimsSpan(staged) == named) return staged;
  }
  std::optional<PackedRange> declared = PackedElementRange(dt, ctx, arena);
  if (declared && PackedDimsSpan({*declared}) == named) return {*declared};
  return {PackedRange::Implicit(named)};
}

static std::vector<std::pair<Expr*, Expr*>> PackedDimsOf(const DataType& dt) {
  std::vector<std::pair<Expr*, Expr*>> dims = dt.enum_array_dims;
  if (dims.empty() && dt.packed_dim_left != nullptr) {
    dims.emplace_back(dt.packed_dim_left, dt.packed_dim_right);
    dims.insert(dims.end(), dt.extra_packed_dims.begin(),
                dt.extra_packed_dims.end());
  }
  return dims;
}

static bool HasPackedElement(const DataType& dt) {
  return dt.kind == DataTypeKind::kNamed || dt.kind == DataTypeKind::kStruct ||
         dt.kind == DataTypeKind::kUnion || !dt.enum_array_dims.empty();
}

static std::optional<size_t> SignedElementDepth(const StagedType& behind,
                                                SimContext& ctx) {
  const auto& folded = ctx.SignedElementDepths();
  if (auto it = folded.find(behind.type); it != folded.end()) return it->second;
  const std::optional<size_t> kPart =
      SignedPartDepth(*behind.type, behind.scope, ctx);
  if (!kPart) return std::nullopt;
  return *kPart - 1;
}

const DataType* PackedTypeOf(const RtlirVariable& var, const SimContext& ctx) {
  if (var.enum_type_name.empty()) return var.dtype;
  const DataType* ranged = StagedTypeBehind(*var.written_type, ctx).type;
  const bool kIsArray =
      ranged != nullptr && ranged->kind == DataTypeKind::kNamed;
  return kIsArray ? var.written_type : var.dtype;
}

void RecordPackedRange(const DataType* dt, Variable* v, SimContext& ctx,
                       Arena& arena) {
  if (dt == nullptr) return;
  const StagedType kBehind = StagedTypeBehind(*dt, ctx);
  dt = kBehind.type;
  if (dt == nullptr) return;
  const std::vector<std::pair<Expr*, Expr*>> kDims = PackedDimsOf(*dt);
  if (kDims.empty()) return;
  auto eval = [&](const Expr* e) {
    return SelectBoundValue(EvalExpr(e, ctx, arena));
  };
  auto span = [](int64_t l, int64_t r) {
    return static_cast<uint64_t>((l >= r ? l - r : r - l) + 1);
  };
  uint64_t stride = 1;
  std::vector<PackedRange> inner;
  for (size_t i = 1; i < kDims.size(); ++i) {
    inner.push_back({eval(kDims[i].first), eval(kDims[i].second)});
    stride *= span(inner.back().left, inner.back().right);
  }
  PackedRange range{eval(kDims[0].first), eval(kDims[0].second)};
  uint64_t outer = span(range.left, range.right) * stride;
  if (HasPackedElement(*dt) && outer > 0 && v->value.width > outer &&
      v->value.width % outer == 0) {
    auto named = static_cast<uint32_t>(v->value.width / outer);
    std::vector<PackedRange> element =
        PackedElementDims(kBehind, named, ctx, arena);
    inner.insert(inner.end(), element.begin(), element.end());
    stride *= named;
  }
  if (stride > 1) {
    v->packed_elem_width = static_cast<uint32_t>(stride);
    v->inner_packed_dims = std::move(inner);
  }
  if (span(range.left, range.right) * stride != v->value.width) return;
  v->packed_range = range;
  v->has_packed_range = true;
  v->signed_elem_depth = SignedElementDepth(kBehind, ctx);
}

static Variable* NewElementShape(const DataType* dt, uint32_t width,
                                 SimContext& ctx, Arena& arena) {
  auto* shape = arena.Create<Variable>();
  shape->value = MakeLogic4Vec(arena, width);
  RecordPackedRange(dt, shape, ctx, arena);
  return shape;
}

void ShapePackedElements(const DataType* dt, QueueObject* q, SimContext& ctx,
                         Arena& arena) {
  Variable* shape = NewElementShape(dt, q->elem_width, ctx, arena);
  shape->is_4state = q->is_4state;
  shape->is_signed = q->is_signed;
  q->element_shape = shape;
}

void ShapePackedElements(const DataType* dt, AssocArrayObject* aa,
                         SimContext& ctx, Arena& arena) {
  Variable* shape = NewElementShape(dt, aa->elem_width, ctx, arena);
  shape->is_4state = aa->is_4state;
  shape->is_signed = aa->is_signed;
  aa->element_shape = shape;
}

static bool EveryNameHasStorage(const Expr* expr, SimContext& ctx) {
  std::vector<const Expr*> scoped;
  ForEachEvaluatedSubExpr(expr, [&](const Expr* e) {
    if (e->kind != ExprKind::kMemberAccess) return;
    if (e->is_scope_resolution) scoped.push_back(e->lhs);
    scoped.push_back(e->rhs);
  });
  bool all = true;
  ForEachEvaluatedSubExpr(expr, [&](const Expr* e) {
    if (e->kind == ExprKind::kCall) all = false;
    if (e->kind != ExprKind::kIdentifier) return;
    if (std::find(scoped.begin(), scoped.end(), e) != scoped.end()) return;
    if (ctx.FindVariable(e->text) == nullptr &&
        ctx.FindArrayInfo(e->text) == nullptr)
      all = false;
  });
  return all;
}

static bool HoldsXZLiteral(const Expr* expr) {
  bool found = false;
  ForEachEvaluatedSubExpr(expr, [&](const Expr* e) {
    if (e->kind != ExprKind::kUnbasedUnsizedLiteral &&
        e->kind != ExprKind::kIntegerLiteral)
      return;
    std::string_view text = e->text;
    auto tick = text.find('\'');
    if (tick == std::string_view::npos) return;
    if (text.find_first_of("xXzZ?", tick + 1) != std::string_view::npos)
      found = true;
  });
  return found;
}

static const Variable* PackageVariableNamed(const Expr* e, SimContext& ctx) {
  const bool kPackageName = e->is_scope_resolution && e->lhs != nullptr &&
                            e->lhs->kind == ExprKind::kIdentifier &&
                            e->rhs != nullptr &&
                            e->rhs->kind == ExprKind::kIdentifier;
  if (!kPackageName) return nullptr;
  return ctx.FindVariable(std::string(e->lhs->text) + "." +
                          std::string(e->rhs->text));
}

static bool IsUnknownClassConstant(const Expr* e, SimContext& ctx) {
  const ClassTypeInfo* cls =
      e->is_scope_resolution && e->lhs != nullptr && e->rhs != nullptr
          ? ctx.FindClassType(e->lhs->text)
          : nullptr;
  if (cls == nullptr) return false;
  auto shape = cls->enum_literal_shapes.find(std::string(e->rhs->text));
  return shape != cls->enum_literal_shapes.end() && shape->second.xz != 0;
}

static bool NamesAnUnknownValue(const Expr* expr, SimContext& ctx) {
  bool found = false;
  ForEachEvaluatedSubExpr(expr, [&](const Expr* e) {
    const Variable* v = nullptr;
    if (e->kind == ExprKind::kIdentifier) v = ctx.FindVariable(e->text);
    if (e->kind == ExprKind::kMemberAccess) {
      v = PackageVariableNamed(e, ctx);
      if (IsUnknownClassConstant(e, ctx)) found = true;
    }
    if (v != nullptr && HasUnknownBits(v->value)) found = true;
  });
  return found;
}

const DataType* ParamValueType(const RtlirParamDecl& param) {
  return param.type_param_actual != nullptr ? param.type_param_actual
                                            : param.decl_type;
}

void ReevaluateParamValue(const RtlirParamDecl& param, Variable* var,
                          SimContext& ctx, Arena& arena) {
  uint32_t width = var->value.width;
  if (param.from_override && param.override_expr == nullptr) return;
  const Expr* expr = param.override_expr != nullptr ? param.override_expr
                                                    : param.default_value;
  if (expr == nullptr) return;
  bool folded = width <= 64 && param.is_resolved && !HoldsXZLiteral(expr) &&
                !NamesAnUnknownValue(expr, ctx);
  if (!folded && EveryNameHasStorage(expr, ctx)) {
    Logic4Vec value = EvalExpr(expr, ctx, arena, width);
    var->value = OwnRhsWords(ResizeToWidth(value, width, arena), arena);
    const DataType* type = ParamValueType(param);
    if (type != nullptr && !DeclaredTypeIs4State(*type, ctx))
      CoerceTo2State(var->value);
  }
}

bool UnfoldedParamEvaluable(const RtlirParamDecl& param, SimContext& ctx) {
  const Expr* expr = param.override_expr != nullptr ? param.override_expr
                                                    : param.default_value;
  return !param.is_type_param && expr != nullptr &&
         EveryNameHasStorage(expr, ctx);
}

uint64_t NetDecayTicks(const RtlirNet& net, const TimeScale& scale,
                       TimeUnit precision) {
  if (net.decay_is_real) {
    return RealDelayToTicks(net.decay_real, scale, precision);
  }
  return DelayToTicks(net.decay_ticks, scale, precision);
}

static void SetNettypeNetDefault(std::string_view name, const RtlirNet& net,
                                 Variable& storage, SimContext& ctx,
                                 Arena& arena) {
  const StructTypeInfo* layout = ctx.GetVariableStructType(name);
  if (layout != nullptr && !layout->is_packed) {
    storage.value = NonexistentAggregateElement(*layout, ctx, arena);
  } else if (net.default_is_zero) {
    for (uint32_t i = 0; i < storage.value.nwords; ++i)
      storage.value.words[i] = {0, 0};
  }
}

static bool IsRealKind(DataTypeKind kind) {
  return kind == DataTypeKind::kReal || kind == DataTypeKind::kShortreal ||
         kind == DataTypeKind::kRealtime;
}

static void RecordEnumeration(std::string_view name,
                              std::string_view enumeration,
                              const Variable* storage, SimContext& ctx) {
  if (enumeration.empty()) return;
  ctx.SetVariableEnumType(name, enumeration);
  ctx.SetStorageEnumType(storage, enumeration);
}

Net* CreateNetStorage(std::string_view name, const RtlirNet& net,
                      const TimeScale& scale, SimContext& ctx, Arena& arena) {
  auto* created = ctx.CreateNet(
      name, net.net_type, net.width,
      NetSpec{net.charge_strength,
              NetDecayTicks(net, scale, ctx.GlobalPrecision()), net.decays,
              net.is_user_nettype, net.resolve_func, net.is_signed});
  AttachNettypeResolution(*created, net.resolve_func, ctx);
  created->delay = NetDelayTicks(net, scale, ctx, arena);
  created->resolved->is_real = IsRealKind(net.data_kind);
  RecordPackedRange(net.dtype, created->resolved, ctx, arena);
  RegisterAggregateLayout(name, net.dtype, net.width, ctx, arena);
  RecordEnumeration(name, net.enum_type_name, created->resolved, ctx);
  if (net.is_user_nettype)
    SetNettypeNetDefault(name, net, *created->resolved, ctx, arena);
  return created;
}

void CreateDeclaredNet(std::string_view name, const RtlirNet& net,
                       const TimeScale& scale, SimContext& ctx, Arena& arena) {
  CreateNetStorage(name, net, scale, ctx, arena);
  CreateNetArrayElements(name, net, scale, ctx, arena);
}

void RegisterModuleNets(const RtlirModule* mod, SimContext& ctx, Arena& arena) {
  for (const auto& net : mod->nets) {
    CreateDeclaredNet(net.name, net, mod->timescale, ctx, arena);
  }
}

bool PortDefaultsToZero(const RtlirPort& port) {
  if (port.data_kind == DataTypeKind::kString ||
      port.data_kind == DataTypeKind::kEvent) {
    return false;
  }
  return !port.is_4state;
}

static void MarkRealPort(std::string_view name, const RtlirPort& port,
                         Variable& v, SimContext& ctx) {
  if (!IsRealKind(port.data_kind)) return;
  v.is_real = true;
  ctx.RegisterRealVariable(name);
}

static const DataType* PortPackedType(const RtlirPort& port) {
  return port.dtype != nullptr ? port.dtype : port.declared_type;
}

static bool CreatePortArrayElements(std::string_view name,
                                    const RtlirPort& port, SimContext& ctx,
                                    Arena& arena) {
  if (port.num_unpacked_dims != 1 || port.unpacked_dims.size() != 1) {
    return false;
  }
  const RtlirUnpackedDim& dim = port.unpacked_dims.front();
  ArrayInfo info;
  info.lo = static_cast<uint32_t>(dim.Low());
  info.size = dim.Size();
  info.elem_width = port.width;
  info.is_descending = dim.left > dim.right;
  info.is_4state = !PortDefaultsToZero(port);
  info.elem_type_kind = port.type_kind;
  info.elem_is_signed = port.is_signed;
  info.elem_type_is_unpacked_array = port.elem_type_is_unpacked_array;
  ctx.RegisterArray(name, info);
  for (uint32_t i = 0; i < info.size; ++i) {
    auto* key = arena.Create<std::string>(std::string(name) + "[" +
                                          std::to_string(info.lo + i) + "]");
    Variable* elem = nullptr;
    if (port.net_type != NetType::kNone) {
      elem = ctx.CreateNet(*key, port.net_type, port.width,
                           NetSpec{.is_signed = port.is_signed})
                 ->resolved;
    } else {
      elem = ctx.CreateVariable(*key, port.width);
      FillWithX(elem->value);
    }
    if (!info.is_4state) elem->value = MakeLogic4VecVal(arena, port.width, 0);
    elem->is_4state = info.is_4state;
    elem->is_signed = port.is_signed;
    MarkRealPort(*key, port, *elem, ctx);
    RecordPackedRange(PortPackedType(port), elem, ctx, arena);
  }
  return true;
}

void CreatePortVariable(std::string_view name, const RtlirPort& port,
                        SimContext& ctx, Arena& arena) {
  ctx.Vcd().SetVcdPortDirection(name, port.direction);
  if (ctx.FindVariable(name) || ctx.FindArrayInfo(name)) return;
  if (CreatePortArrayElements(name, port, ctx, arena)) return;
  Variable* v = nullptr;
  bool is_net = port.net_type != NetType::kNone;
  if (is_net) {
    v = ctx.CreateNet(name, port.net_type, port.width,
                      NetSpec{.is_signed = port.is_signed})
            ->resolved;
  } else {
    v = ctx.CreateVariable(
        name, port.data_kind == DataTypeKind::kString ? 0 : port.width);
  }
  if (!is_net && PortDefaultsToZero(port))
    v->value = MakeLogic4VecVal(arena, port.width, 0);
  if (port.init_value != nullptr) {
    Logic4Vec init =
        OwnRhsWords(ConvertRealForKnownLhs(
                        EvalExpr(port.init_value, ctx, arena, port.width),
                        IsRealKind(port.data_kind), port.width, arena),
                    arena);
    if (PortDefaultsToZero(port)) CoerceTo2State(init);
    v->value = init;
  }
  if (port.is_signed) v->is_signed = true;
  MarkRealPort(name, port, *v, ctx);
  if (port.data_kind == DataTypeKind::kString) ctx.RegisterStringVariable(name);
  RecordEnumeration(name, port.enum_type_name, v, ctx);
  RecordPackedRange(PortPackedType(port), v, ctx, arena);
  RegisterAggregateLayout(name, port.dtype, port.width, ctx, arena);
  ctx.Vcd().SetVcdVarKind(name, port.type_kind);
}

void RegisterModulePorts(const RtlirModule* mod, SimContext& ctx,
                         Arena& arena) {
  for (const auto& port : mod->ports) CreatePortStorage("", port, ctx, arena);
}

void RegisterModuleSubroutines(const RtlirModule* mod, SimContext& ctx) {
  for (auto* func : mod->function_decls) {
    if (!func->method_class.empty()) continue;
    ctx.RegisterFunction(func->name, func);
  }
}

static bool IsGenBlockDpiImport(const ModuleItem* item,
                                const RtlirModule* mod) {
  return std::ranges::any_of(
      mod->gen_block_dpi_imports,
      [&](const RtlirGenBlockSubroutine& sub) { return sub.decl == item; });
}

void RegisterInstanceSubroutines(const RtlirModule* mod,
                                 const std::string& inst_prefix,
                                 SimContext& ctx, Arena& arena) {
  for (auto* func : mod->function_decls) {
    if (!func->method_class.empty()) continue;
    if (DeclaringGenBlock(func, mod) != nullptr) continue;
    auto* key =
        arena.Create<std::string>(inst_prefix + std::string(func->name));
    ctx.RegisterFunction(*key, func);
    if (func->is_extern && func->is_forkjoin) ctx.DeclareForkjoinTask(*key);
  }
  for (ModuleItem* item : mod->dpi_import_decls) {
    if (IsGenBlockDpiImport(item, mod)) continue;
    ctx.RegisterFunction(
        *arena.Create<std::string>(inst_prefix + std::string(item->name)),
        item);
  }
}

std::string GenBlockName(const HierPath& path) {
  std::string name;
  for (const HierStep& step : path) {
    if (!name.empty()) name += '.';
    name += std::string(step.name);
    if (step.has_index) name += "[" + std::to_string(step.index) + "]";
  }
  return name;
}

std::string GenBlockKey(const HierPath& path) {
  std::string key;
  for (const HierStep& step : path) {
    if (!key.empty()) key += '.';
    key += step.name.empty() ? "$" + std::string(step.external_name)
                             : std::string(step.name);
    if (step.has_index) key += "[" + std::to_string(step.index) + "]";
  }
  return key;
}

static void RegisterGenBlockSubroutine(const RtlirGenBlockSubroutine& sub,
                                       const std::string& key_prefix,
                                       const std::string& inst_prefix,
                                       SimContext& ctx, Arena& arena) {
  GenBlockSubroutineScope scope;
  scope.inst_prefix = inst_prefix;
  scope.gen_block_name = GenBlockName(sub.gen_block_path);
  scope.gen_prefixes.assign(sub.gen_block_prefixes.begin(),
                            sub.gen_block_prefixes.end());
  scope.consts = sub.gen_block_consts;
  scope.path_below_instance = GenerateBlockPath("", sub.gen_block_path);
  auto* key =
      arena.Create<std::string>(key_prefix + GenBlockKey(sub.gen_block_path) +
                                "." + std::string(sub.decl->name));
  ctx.RegisterFunction(*key, sub.decl);
  ctx.RegisterGenBlockSubroutineScope(*key, scope);
  const std::string kBlock = inst_prefix + scope.gen_prefixes.back();
  ctx.RegisterGenBlockSubroutine(kBlock, {sub.decl, std::move(scope)});
}

void RegisterGenBlockSubroutines(const RtlirModule* mod,
                                 const std::string& key_prefix,
                                 const std::string& inst_prefix,
                                 SimContext& ctx, Arena& arena) {
  for (const auto* subs :
       {&mod->gen_block_subroutines, &mod->gen_block_dpi_imports}) {
    for (const RtlirGenBlockSubroutine& sub : *subs)
      RegisterGenBlockSubroutine(sub, key_prefix, inst_prefix, ctx, arena);
  }
}

void RegisterDpiImport(const std::string& key, const ModuleItem* item,
                       const ScopeMap& scope, SimContext& ctx) {
  DpiRuntime& dpi = ctx.AcquireDpiRuntime();
  if (dpi.FindImportOf(item) != nullptr) return;
  DpiRtFunction func;
  func.key = *ctx.GetArena().Create<std::string>(key);
  func.decl = item;
  func.sv_name = item->name;
  func.c_name = item->dpi_c_name.empty() ? item->name : item->dpi_c_name;
  func.return_type = item->return_type.kind;
  func.return_is_unsigned = !item->return_type.is_signed;
  func.is_pure = item->dpi_is_pure;
  func.is_context = item->dpi_is_context;
  func.is_task = item->dpi_is_task;
  func.packed_arg_passing =
      DpiPassingSemanticsOfSpecString(item->dpi_spec_string);
  for (const auto& arg : item->func_args) {
    func.args.push_back(DpiFormalOfArg(arg, scope));
  }
  dpi.RegisterImport(std::move(func));
}

void RegisterCovergroupNesting(const RtlirModule* mod, SimContext& ctx) {
  for (const RtlirGenBlockCovergroup& nested : mod->gen_block_covergroups)
    ctx.Covergroups().RecordNesting(nested);
}

static void RegisterPackageScopedItem(const PackageDecl* pkg, ModuleItem* item,
                                      SimContext& ctx, Arena& arena) {
  if (item->kind == ModuleItemKind::kImportDecl) {
    const ImportItem& imp = item->import_item;
    ctx.RegisterPackageImport(pkg->name, imp.package_name,
                              imp.is_wildcard ? "*" : imp.item_name);
    return;
  }
  auto* key = arena.Create<std::string>(std::string(pkg->name) +
                                        "::" + std::string(item->name));
  if (item->kind == ModuleItemKind::kLetDecl ||
      item->kind == ModuleItemKind::kCovergroupDecl) {
    ctx.RegisterLetDecl(*key, item);
    if (item->covergroup != nullptr)
      ctx.Covergroups().RecordPackage(item->covergroup, pkg->name);
    return;
  }
  if (item->kind == ModuleItemKind::kSequenceDecl) {
    ctx.RegisterSequenceDecl(*key, item);
    return;
  }
  if (item->kind == ModuleItemKind::kPropertyDecl) {
    ctx.RegisterPropertyDecl(*key, item);
    return;
  }
  if (!IsScopeSubroutine(item)) return;
  ctx.RegisterSubroutinePackage(item, pkg->name);
  ctx.RegisterStaticFrameOwner(item, pkg->name);
  ctx.RegisterFunction(*key, item);
  if (item->kind == ModuleItemKind::kDpiImport)
    RegisterDpiImport(*key, item, ScopeMap{}, ctx);
}

void RegisterPackageScopedSubroutines(const RtlirDesign* design,
                                      SimContext& ctx, Arena& arena) {
  for (auto* pkg : design->packages) {
    for (auto* item : pkg->items)
      RegisterPackageScopedItem(pkg, item, ctx, arena);
    RegisterScopeDpiExports(pkg->items, pkg->name, ctx);
  }
}

void RegisterModuleDpiImports(const RtlirModule* mod, const std::string& owner,
                              SimContext& ctx) {
  if (mod->dpi_import_decls.empty()) return;
  const ScopeMap kScope = DpiParameterScope(*mod);
  for (const RtlirGenBlockSubroutine& sub : mod->gen_block_dpi_imports) {
    RegisterDpiImport(owner + GenBlockKey(sub.gen_block_path) + "." +
                          std::string(sub.decl->name),
                      sub.decl, kScope, ctx);
  }
  for (const ModuleItem* item : mod->dpi_import_decls)
    RegisterDpiImport(owner + std::string(item->name), item, kScope, ctx);
}

static void RegisterTypedefItems(const std::vector<ModuleItem*>& items,
                                 std::string_view prefix, SimContext& ctx) {
  for (const ModuleItem* item : items) {
    if (item->kind != ModuleItemKind::kTypedef) continue;
    std::string_view key = item->name;
    if (!prefix.empty()) {
      key = *ctx.GetArena().Create<std::string>(std::string(prefix) +
                                                "::" + std::string(item->name));
    }
    ctx.RegisterTypeDeclaration(key, item);
  }
}

static void RecordImportedType(std::string_view prefix, std::string_view pkg,
                               std::string_view name, bool replaces,
                               SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const std::string kDeclared = std::string(pkg) + "::" + std::string(name);
  if (ctx.FindTypedefItem(kDeclared) == nullptr) return;
  std::string_view seen = name;
  if (!prefix.empty()) {
    seen = *arena.Create<std::string>(std::string(prefix) +
                                      "::" + std::string(name));
  }
  ctx.RegisterImportedTypeName(seen, *arena.Create<std::string>(kDeclared),
                               replaces);
}

static void RecordWildcardTypes(std::string_view prefix,
                                std::string_view package,
                                const CompilationUnit& unit, SimContext& ctx) {
  for (const PackageDecl* pkg : unit.packages) {
    if (pkg->name != package) continue;
    for (const ModuleItem* decl : pkg->items) {
      if (decl->kind == ModuleItemKind::kTypedef)
        RecordImportedType(prefix, package, decl->name, false, ctx);
    }
  }
}

static void RecordImportedTypes(const std::vector<ModuleItem*>& items,
                                std::string_view prefix,
                                const CompilationUnit& unit, SimContext& ctx) {
  for (const ModuleItem* item : items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& imported = item->import_item;
    if (imported.is_wildcard) {
      RecordWildcardTypes(prefix, imported.package_name, unit, ctx);
    } else {
      RecordImportedType(prefix, imported.package_name, imported.item_name,
                         true, ctx);
    }
  }
}

static void RecordScopeImports(const std::vector<ModuleDecl*>& decls,
                               const CompilationUnit& unit, SimContext& ctx) {
  for (const ModuleDecl* decl : decls)
    RecordImportedTypes(decl->items, {}, unit, ctx);
}

static void RecordUnitImports(const CompilationUnit& unit, SimContext& ctx) {
  RecordImportedTypes(unit.cu_items, {}, unit, ctx);
  RecordImportedTypes(unit.cu_items, "$unit", unit, ctx);
  for (const PackageDecl* pkg : unit.packages)
    RecordImportedTypes(pkg->items, pkg->name, unit, ctx);
  RecordScopeImports(unit.modules, unit, ctx);
  RecordScopeImports(unit.interfaces, unit, ctx);
  RecordScopeImports(unit.programs, unit, ctx);
  RecordScopeImports(unit.checkers, unit, ctx);
}

static void RegisterScopeTypedefs(const std::vector<ModuleDecl*>& decls,
                                  SimContext& ctx) {
  for (const ModuleDecl* decl : decls)
    RegisterTypedefItems(decl->items, {}, ctx);
}

static void RegisterTypeDeclarations(const RtlirDesign* design,
                                     SimContext& ctx) {
  RegisterTypedefItems(design->argument_typedefs, {}, ctx);
  const CompilationUnit* unit = design->compilation_unit;
  RegisterTypedefItems(unit->cu_items, {}, ctx);
  RegisterTypedefItems(unit->cu_items, "$unit", ctx);
  RegisterUnitCovergroups(unit->cu_items, {}, ctx);
  RegisterUnitCovergroups(unit->cu_items, "$unit", ctx);
  if (!design->compilation_units.empty()) {
    ForEachUnitScope(design, ctx.GetArena(),
                     [&](const CompilationUnit& own, std::string_view scope) {
                       RegisterTypedefItems(own.cu_items, scope, ctx);
                       RegisterUnitCovergroups(own.cu_items, scope, ctx);
                     });
  }
  for (const PackageDecl* pkg : unit->packages)
    RegisterTypedefItems(pkg->items, pkg->name, ctx);
  RegisterScopeTypedefs(unit->modules, ctx);
  RegisterScopeTypedefs(unit->interfaces, ctx);
  RegisterScopeTypedefs(unit->programs, ctx);
  RegisterScopeTypedefs(unit->checkers, ctx);
  RecordUnitImports(*unit, ctx);
}

void RegisterTypeTargets(const RtlirDesign* design, SimContext& ctx) {
  RegisterTypeDeclarations(design, ctx);
  for (const auto& [kAlias, kTarget] : design->type_targets)
    ctx.RegisterTypeTarget(kAlias, kTarget);
}

static ClassTypeInfo* ClassNamedByTypedef(const DataType& target,
                                          const ClassTypeInfo* holder,
                                          SimContext& ctx, Arena& arena) {
  if (target.kind != DataTypeKind::kNamed) return nullptr;
  ClassTypeInfo* generic = nullptr;
  if (!target.scope_name.empty()) {
    generic = ctx.FindClassType(std::string(target.scope_name) +
                                "::" + std::string(target.type_name));
  }
  if (generic == nullptr) generic = ctx.FindClassType(target.type_name);
  if (generic == nullptr) return nullptr;
  ctx.PushMethodClass(holder);
  ClassTypeInfo* spec = SpecializationOf(
      generic, ActualsUnderSpecialization(holder, target.type_params, ctx), ctx,
      arena);
  ctx.PopMethodClass();
  return spec;
}

void RegisterClassScopeTypedefAliases(ClassTypeInfo* info, SimContext& ctx,
                                      Arena& arena) {
  if (info->decl == nullptr) return;
  for (const ClassMember* member : info->decl->members) {
    if (member->kind != ClassMemberKind::kTypedef) {
      continue;
    }
    if (!member->typedef_item->unpacked_dims.empty()) continue;
    auto* alias = arena.Create<std::string>(std::string(info->name) +
                                            "::" + std::string(member->name));
    const DataType& target = member->typedef_item->typedef_type;
    const ClassTypeInfo* registered = ctx.FindClassType(*alias);
    if (registered != nullptr &&
        (target.type_params.empty() || registered->param_actuals != nullptr)) {
      continue;
    }
    ClassTypeInfo* cls = ClassNamedByTypedef(target, info, ctx, arena);
    if (cls != nullptr) ctx.RegisterClassType(*alias, cls);
  }
}

static ClassTypeInfo* ClassNamedByDesignTypedef(std::string_view alias,
                                                ClassTypeInfo* target,
                                                SimContext& ctx, Arena& arena) {
  const DataType* declared = ctx.FindTypeDeclaration(alias);
  for (size_t hops = 0;
       declared != nullptr && declared->kind == DataTypeKind::kNamed &&
       declared->type_params.empty() && hops < ctx.TypeDeclarationCount();
       ++hops) {
    declared = ctx.FindTypeDeclaration(declared->type_name);
  }
  if (declared == nullptr || declared->kind != DataTypeKind::kNamed ||
      declared->type_params.empty()) {
    return target;
  }
  return SpecializationOf(target, declared->type_params, ctx, arena);
}

static ClassTypeInfo* NestedClassNamedBy(const DataType& declared,
                                         SimContext& ctx, Arena& arena) {
  if (ClassTypeInfo* nested = NestedClassAlongScopes(declared, ctx, arena))
    return nested;
  if (declared.kind != DataTypeKind::kNamed || declared.scope_name.empty() ||
      ctx.FindClassType(declared.scope_name) == nullptr)
    return nullptr;
  return ctx.FindClassType(std::string(declared.scope_name) +
                           "::" + std::string(declared.type_name));
}

void RegisterClassTypeAliases(const RtlirDesign* design, SimContext& ctx,
                              Arena& arena) {
  for (const auto& [kAlias, kTarget] : design->type_targets) {
    if (ctx.FindClassType(kAlias) != nullptr) continue;
    const DataType* declared = ctx.FindTypeDeclaration(kAlias);
    if (ClassTypeInfo* nested = declared != nullptr
                                    ? NestedClassNamedBy(*declared, ctx, arena)
                                    : nullptr) {
      ctx.RegisterClassType(
          kAlias,
          SpecializationOf(nested, OwnClassActuals(*declared), ctx, arena));
      continue;
    }
    ClassTypeInfo* cls = ctx.FindClassType(kTarget);
    if (cls != nullptr) {
      ctx.RegisterClassType(kAlias,
                            ClassNamedByDesignTypedef(kAlias, cls, ctx, arena));
    }
  }
  for (ClassTypeInfo* info : ctx.RegisteredClassTypes())
    RegisterClassScopeTypedefAliases(info, ctx, arena);
}

std::string UnitBuiltinClassKey(const DataType& type) {
  bool std_or_bare = type.scope_name.empty() || type.scope_name == "std";
  bool builtin =
      type.type_name == "process" || type.type_name == "weak_reference";
  if (type.kind != DataTypeKind::kNamed || !std_or_bare || !builtin) return {};
  return std::string(type.type_name);
}

static std::string PackageClassKeyIn(const RtlirDesign* design,
                                     std::string_view pkg,
                                     std::string_view name) {
  for (const auto* p : design->packages) {
    if (p->name != pkg) continue;
    for (const auto* item : p->items) {
      if (item->kind == ModuleItemKind::kClassDecl &&
          item->class_decl->name == name)
        return std::string(pkg) + "::" + std::string(name);
    }
  }
  return {};
}

static std::string UnitScopeClassKey(const RtlirDesign* design,
                                     std::string_view name) {
  for (const auto* cls : design->cu_class_decls) {
    if (cls->name == name) return std::string(name);
  }
  for (const auto* item : design->compilation_unit->cu_items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& imp = item->import_item;
    if (!imp.is_wildcard && imp.item_name != name) continue;
    std::string key = PackageClassKeyIn(design, imp.package_name, name);
    if (!key.empty()) return key;
  }
  return {};
}

static const DataType* TypedefNamed(const DataType& type,
                                    std::string_view package,
                                    const SimContext& ctx) {
  if (!type.scope_name.empty())
    return ctx.FindTypeDeclaration(std::string(type.scope_name) +
                                   "::" + std::string(type.type_name));
  if (!package.empty()) {
    if (const DataType* own = ctx.FindTypeDeclaration(
            std::string(package) + "::" + std::string(type.type_name)))
      return own;
  }
  return ctx.FindTypeDeclaration(type.type_name);
}

const DataType& DeclaredThroughTypedefs(const DataType& type,
                                        std::string_view package,
                                        const SimContext& ctx) {
  const DataType* named = &type;
  std::vector<const DataType*> seen{named};
  while (named->kind == DataTypeKind::kNamed) {
    const DataType* next = TypedefNamed(*named, package, ctx);
    if (next == nullptr || next->kind != DataTypeKind::kNamed ||
        std::ranges::find(seen, next) != seen.end())
      break;
    named = next;
    seen.push_back(named);
  }
  return *named;
}

static const ClassDecl* ClassDeclIn(const std::vector<ModuleItem*>& items,
                                    std::string_view name) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kClassDecl &&
        item->class_decl->name == name)
      return item->class_decl;
  }
  return nullptr;
}

namespace {

struct OuterClass {
  const ClassDecl* decl = nullptr;
  std::string_view package;
};

}  // namespace

static OuterClass OuterClassOf(const RtlirDesign* design, const DataType& type,
                               std::string_view package) {
  if (type.outer_scope_names.size() > 1) return {};
  std::string_view in =
      type.outer_scope_names.empty() ? package : type.outer_scope_names.front();
  for (const PackageDecl* pkg : design->packages) {
    if (pkg->name != in) continue;
    if (const ClassDecl* cls = ClassDeclIn(pkg->items, type.scope_name))
      return {.decl = cls, .package = pkg->name};
  }
  if (!type.outer_scope_names.empty()) return {};
  for (const ClassDecl* cls : design->cu_class_decls) {
    if (cls->name == type.scope_name) return {.decl = cls, .package = {}};
  }
  return {};
}

std::string NestedClassKeyOf(const RtlirDesign* design, const DataType& type,
                             std::string_view package) {
  if (type.kind != DataTypeKind::kNamed || type.scope_name.empty()) return {};
  const OuterClass kOuter = OuterClassOf(design, type, package);
  if (NestedClassInHierarchy(kOuter.decl, type.type_name,
                             design->compilation_unit) == nullptr)
    return {};
  std::string key(kOuter.package);
  if (!key.empty()) key += "::";
  key.append(type.scope_name).append("::").append(type.type_name);
  return key;
}

static std::string UnitClassKey(const RtlirDesign* design,
                                const DataType& type) {
  std::string key = UnitBuiltinClassKey(type);
  if (!key.empty() || type.kind != DataTypeKind::kNamed) return key;
  if (!type.scope_name.empty())
    return PackageClassKeyIn(design, type.scope_name, type.type_name);
  return UnitScopeClassKey(design, type.type_name);
}

void RegisterUnitClassVariables(const RtlirDesign* design, SimContext& ctx,
                                Arena& arena) {
  for (const auto* item : design->compilation_unit->cu_items) {
    if (item->kind != ModuleItemKind::kVarDecl) continue;
    const DataType& type = DeclaredThroughTypedefs(item->data_type, {}, ctx);
    std::string key = UnitClassKey(design, type);
    if (key.empty()) key = NestedClassKeyOf(design, type, {});
    if (key.empty()) continue;
    ctx.SetVariableClassType(item->name, *arena.Create<std::string>(key));
    RecordClassParamActuals(item->name, key, OwnClassActuals(type), ctx);
  }
}

}  // namespace delta
