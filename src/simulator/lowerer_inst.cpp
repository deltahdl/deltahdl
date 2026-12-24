#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/rtlir.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "parser/expr_substitute.h"
#include "simulator/checker_actuals.h"
#include "simulator/clocking.h"
#include "simulator/deferred_caller.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/evaluation.h"
#include "simulator/gen_block_const_frame.h"
#include "simulator/inout_port_link.h"
#include "simulator/lowerer.h"
#include "simulator/lowerer_child.h"
#include "simulator/lowerer_register.h"
#include "simulator/net.h"
#include "simulator/process.h"
#include "simulator/sequence_flatten.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"
#include "simulator/vcd_dump_state.h"

namespace delta {

static void RecordInputPortSource(const RtlirPortBinding& binding,
                                  const std::string& port_name,
                                  const std::string& parent_prefix,
                                  SimContext& ctx) {
  if (binding.connection->kind != ExprKind::kIdentifier) return;
  ctx.Vcd().SetVcdPortSource(
      port_name, parent_prefix + std::string(binding.connection->text));
}

static void RecordConcatPortDirections(const std::string& prefix,
                                       const Expr* expr, Direction direction,
                                       SimContext& ctx, Arena& arena) {
  while (expr != nullptr && expr->kind == ExprKind::kSelect) expr = expr->base;
  if (expr == nullptr) return;
  if (expr->kind == ExprKind::kConcatenation) {
    for (const Expr* element : expr->elements)
      RecordConcatPortDirections(prefix, element, direction, ctx, arena);
    return;
  }
  if (expr->kind != ExprKind::kIdentifier) return;
  ctx.Vcd().SetVcdPortDirection(
      *arena.Create<std::string>(prefix + std::string(expr->text)), direction);
}

void CreatePortStorage(const std::string& prefix, const RtlirPort& port,
                       SimContext& ctx, Arena& arena) {
  if (!port.name.empty()) {
    CreatePortVariable(
        *arena.Create<std::string>(prefix + std::string(port.name)), port, ctx,
        arena);
    return;
  }
  const Expr* root = port.port_expr;
  while (root != nullptr && root->kind == ExprKind::kSelect) root = root->base;
  if (root != nullptr && root->kind == ExprKind::kConcatenation) {
    RecordConcatPortDirections(prefix, root, port.direction, ctx, arena);
    return;
  }
  if (root == nullptr || root->kind != ExprKind::kIdentifier ||
      port.selected_width == 0) {
    return;
  }
  RtlirPort vector = port;
  vector.width = port.selected_width;
  CreatePortVariable(
      *arena.Create<std::string>(prefix + std::string(root->text)), vector, ctx,
      arena);
}

static bool IsDrivableOutputConnection(ExprKind k) {
  return k == ExprKind::kIdentifier || k == ExprKind::kSelect ||
         k == ExprKind::kConcatenation || k == ExprKind::kAssignmentPattern ||
         k == ExprKind::kStreamingConcat || k == ExprKind::kMemberAccess;
}

static DataTypeKind BoundPortType(const RtlirModuleInst& inst,
                                  const RtlirPortBinding& binding) {
  DataTypeKind type = DataTypeKind::kImplicit;
  for (const RtlirPort& port : inst.resolved->ports) {
    if (port.name == binding.port_name) type = port.data_kind;
  }
  return type;
}

static std::string_view PortStorageName(const RtlirPortBinding& binding) {
  if (binding.port_expr != nullptr &&
      binding.port_expr->kind == ExprKind::kIdentifier) {
    return binding.port_expr->text;
  }
  return binding.port_name;
}

static std::vector<std::string> ElementQueueNames(const std::string& array,
                                                  SimContext& ctx) {
  std::vector<std::string> names;
  const ArrayInfo* info = ctx.FindArrayInfo(array);
  if (info == nullptr || !info->elements_are_queues) return names;
  const uint32_t kCount = ArrayElementCount(*info);
  names.reserve(kCount);
  for (uint32_t i = 0; i < kCount; ++i)
    names.push_back(array + ArrayElementSuffixAt(*info, i));
  return names;
}

static bool IsConnectablePortBinding(const RtlirModuleInst& inst,
                                     const RtlirPortBinding& binding,
                                     const std::string& inst_seg,
                                     SimContext& ctx) {
  if (!binding.connection) return false;
  const std::string kStorage = inst_seg + std::string(PortStorageName(binding));
  const bool kVariableSize = NamesVariableSizeArray(kStorage, ctx) ||
                             !ElementQueueNames(kStorage, ctx).empty();
  if (kVariableSize && binding.unconnected) return false;
  DataTypeKind type = BoundPortType(inst, binding);
  bool has_value = kVariableSize || binding.width != 0 ||
                   type == DataTypeKind::kString ||
                   type == DataTypeKind::kEvent;
  return has_value && (binding.direction == Direction::kInput ||
                       binding.direction == Direction::kOutput ||
                       binding.direction == Direction::kInout ||
                       binding.direction == Direction::kRef);
}

static Expr* MakeLocalPortId(std::string_view port_name, Arena& arena) {
  auto* name_str = arena.Create<std::string>(std::string(port_name));
  auto* local_id = arena.Create<Expr>();
  local_id->kind = ExprKind::kIdentifier;
  local_id->text = *name_str;
  return local_id;
}

static const RtlirPort* FindChildPort(const RtlirModuleInst& inst,
                                      std::string_view name) {
  for (const auto& p : inst.resolved->ports) {
    if (p.name == name) return &p;
  }
  return nullptr;
}

static Expr* QualifiedPortExpr(const Expr* e, const std::string& inst_seg,
                               Arena& arena) {
  if (e == nullptr) return nullptr;
  auto* copy = arena.Create<Expr>(*e);
  if (e->kind == ExprKind::kIdentifier) {
    copy->text = *arena.Create<std::string>(inst_seg + std::string(e->text));
    return copy;
  }
  copy->lhs = QualifiedPortExpr(e->lhs, inst_seg, arena);
  if (e->kind != ExprKind::kMemberAccess) {
    copy->rhs = QualifiedPortExpr(e->rhs, inst_seg, arena);
  }
  copy->condition = QualifiedPortExpr(e->condition, inst_seg, arena);
  copy->true_expr = QualifiedPortExpr(e->true_expr, inst_seg, arena);
  copy->false_expr = QualifiedPortExpr(e->false_expr, inst_seg, arena);
  copy->base = QualifiedPortExpr(e->base, inst_seg, arena);
  copy->index = QualifiedPortExpr(e->index, inst_seg, arena);
  copy->index_end = QualifiedPortExpr(e->index_end, inst_seg, arena);
  copy->repeat_count = QualifiedPortExpr(e->repeat_count, inst_seg, arena);
  for (auto*& element : copy->elements) {
    element = QualifiedPortExpr(element, inst_seg, arena);
  }
  return copy;
}

static bool IsInstanceElement(const Expr* conn) {
  return conn->kind == ExprKind::kSelect && conn->base != nullptr &&
         conn->base->kind == ExprKind::kIdentifier && conn->index != nullptr &&
         conn->index->kind == ExprKind::kIntegerLiteral &&
         conn->index_end == nullptr;
}

static bool NamesInstance(const Expr* e) {
  return e->kind == ExprKind::kIdentifier || IsInstanceElement(e);
}

static std::string InstanceNameOf(const Expr* head) {
  if (head->kind == ExprKind::kIdentifier) return std::string(head->text);
  return std::string(head->base->text) + "[" +
         std::to_string(head->index->int_val) + "]";
}

static const Expr* ConnectedInterfaceInstance(const Expr* conn,
                                              std::string_view type_name,
                                              const CompilationUnit* cu) {
  if (conn == nullptr) return nullptr;
  if (NamesInstance(conn)) return conn;
  if (conn->kind != ExprKind::kMemberAccess || !NamesInstance(conn->lhs)) {
    return nullptr;
  }
  for (const ModuleDecl* ifc : cu->interfaces) {
    if (ifc->name != type_name) continue;
    for (const ModportDecl* mp : ifc->modports) {
      if (mp->name == conn->rhs->text) return conn->lhs;
    }
  }
  return nullptr;
}

static void BindPortToInstance(const std::string& port_key,
                               const std::string& instance_key, SimContext& ctx,
                               Arena& arena) {
  ctx.RegisterInterfacePortInstance(port_key, instance_key);
  if (Variable* own = ctx.FindVariable(port_key)) {
    own->value =
        MakeLogic4VecVal(arena, 64, ctx.VirtualInterfaceHandle(instance_key));
  }
}

std::string Lowerer::ConnectedInstanceKey(std::string_view name) const {
  std::string key = ConnectedInstancePath(name);
  std::string_view through_port = ctx_.FindInterfacePortInstance(key);
  return through_port.empty() ? key : std::string(through_port);
}

static const Expr* ConnectedInstanceHead(const Expr* conn) {
  if (conn == nullptr) return nullptr;
  if (NamesInstance(conn)) return conn;
  const bool kModport =
      conn->kind == ExprKind::kMemberAccess && NamesInstance(conn->lhs);
  return kModport ? conn->lhs : nullptr;
}

const RtlirModule* Lowerer::ConnectedInterface(const RtlirPort& port,
                                               const Expr* conn,
                                               std::string& instance) const {
  std::string_view type_name = port.interface_type_name;
  const Expr* head = type_name.empty()
                         ? ConnectedInstanceHead(conn)
                         : ConnectedInterfaceInstance(
                               conn, type_name, design_->compilation_unit);
  if (head == nullptr) return nullptr;
  instance = InstanceNameOf(head);
  if (type_name.empty())
    type_name = ctx_.FindInstanceType(ConnectedInstanceKey(instance));
  auto it = design_->all_modules.find(type_name);
  return it != design_->all_modules.end() ? it->second : nullptr;
}

static void RegisterRunningIn(std::string_view key, ModuleItem* def,
                              const std::string& inst_prefix, SimContext& ctx) {
  ctx.RegisterFunction(key, def);
  GenBlockSubroutineScope scope;
  scope.inst_prefix = inst_prefix;
  ctx.RegisterGenBlockSubroutineScope(key, std::move(scope));
}

static void AliasVariableMembers(const RtlirModule* ifc,
                                 const std::string& port_prefix,
                                 const std::string& conn_prefix,
                                 SimContext& ctx, Arena& arena) {
  auto alias = [&](std::string_view name) {
    auto* key = arena.Create<std::string>(port_prefix + std::string(name));
    ctx.AliasVariable(*key, conn_prefix + std::string(name));
  };
  for (const auto& var : ifc->variables) alias(var.name);
  for (const auto& param : ifc->params) alias(param.name);
}

static const ModportDecl* SelectedModport(const RtlirPort& port,
                                          const Expr* conn,
                                          const RtlirModule* ifc,
                                          const CompilationUnit* cu) {
  std::string_view name = conn->kind == ExprKind::kMemberAccess
                              ? conn->rhs->text
                              : port.declared_type->modport_name;
  if (name.empty()) return nullptr;
  for (const ModuleDecl* decl : cu->interfaces) {
    if (decl->name != ifc->name) continue;
    for (const ModportDecl* mp : decl->modports) {
      if (mp->name == name) return mp;
    }
  }
  return nullptr;
}

void Lowerer::RegisterModportExpressions(const RtlirPort& port,
                                         const Expr* conn,
                                         const RtlirModule* ifc,
                                         const std::string& port_key,
                                         const std::string& instance_key) {
  const ModportDecl* modport =
      SelectedModport(port, conn, ifc, design_->compilation_unit);
  if (modport == nullptr) return;
  for (const ModportPort& mp_port : modport->ports) {
    if (!mp_port.is_named_port || mp_port.expr == nullptr) continue;
    ctx_.RegisterModportExpression(
        port_key + "." + std::string(mp_port.name),
        ModportExpressionPort{mp_port.expr, instance_key + "."});
  }
}

static bool DeclaresForkjoin(const RtlirModule* ifc, std::string_view name) {
  for (const ModuleItem* proto : ifc->function_decls) {
    if (proto->name == name && proto->is_extern && proto->is_forkjoin)
      return true;
  }
  return false;
}

void Lowerer::RegisterExportedSubroutines(const RtlirModuleInst& inst,
                                          std::string_view port_name,
                                          const RtlirModule* ifc,
                                          const std::string& instance_key) {
  std::string child_prefix = inst_prefix_ + std::string(inst.inst_name) + ".";
  for (ModuleItem* def : inst.resolved->function_decls) {
    if (def->method_class != port_name) continue;
    std::string tail = "." + std::string(def->name);
    auto* own = arena_.Create<std::string>(child_prefix);
    own->append(port_name).append(tail);
    RegisterRunningIn(*own, def, child_prefix, ctx_);
    if (DeclaresForkjoin(ifc, def->name)) {
      ctx_.AddForkjoinDefinition(instance_key + tail, *own);
    } else {
      RegisterRunningIn(*arena_.Create<std::string>(instance_key + tail), def,
                        child_prefix, ctx_);
    }
  }
}

bool Lowerer::TryAliasInterfacePort(const RtlirModuleInst& inst,
                                    const RtlirPortBinding& binding) {
  const RtlirPort* port = FindChildPort(inst, binding.port_name);
  if (!port || !port->is_interface_port) return false;
  std::string port_key = inst_prefix_ + std::string(inst.inst_name) + "." +
                         std::string(binding.port_name);
  if (port->unpacked_dims.size() == 1) {
    return AliasInterfaceArrayPort(inst, binding, *port, port_key);
  }
  std::string instance;
  const RtlirModule* ifc =
      ConnectedInterface(*port, binding.connection, instance);
  if (ifc == nullptr) return false;
  AliasInterfacePortTo(inst, binding, ifc, port_key, instance);
  return true;
}

bool Lowerer::AliasInterfaceArrayPort(const RtlirModuleInst& inst,
                                      const RtlirPortBinding& binding,
                                      const RtlirPort& port,
                                      const std::string& port_key) {
  const Expr* conn = binding.connection;
  if (conn == nullptr || conn->kind != ExprKind::kIdentifier) return false;
  const RtlirUnpackedDim& dim = port.unpacked_dims[0];
  int64_t step = dim.left <= dim.right ? 1 : -1;
  for (const RtlirModuleInst& element : port_parent_->children) {
    if (element.array.name != conn->text) continue;
    int64_t position = element.array.index - element.array.left;
    if (position < 0) position = -position;
    if (position >= static_cast<int64_t>(dim.Size())) continue;
    std::string port_element =
        port_key + "[" + std::to_string(dim.left + (step * position)) + "]";
    AliasInterfacePortTo(inst, binding, element.resolved, port_element,
                         std::string(element.inst_name));
  }
  return true;
}

void Lowerer::AliasInterfacePortTo(const RtlirModuleInst& inst,
                                   const RtlirPortBinding& binding,
                                   const RtlirModule* ifc,
                                   const std::string& port_key,
                                   const std::string& instance) {
  const RtlirPort* port = FindChildPort(inst, binding.port_name);
  std::string instance_key = ConnectedInstanceKey(instance);
  BindPortToInstance(port_key, instance_key, ctx_, arena_);
  RegisterExportedSubroutines(inst, binding.port_name, ifc, instance_key);
  RegisterModportExpressions(*port, binding.connection, ifc, port_key,
                             instance_key);
  std::string port_prefix = port_key + ".";
  std::string conn_prefix = ConnectedInstancePath(instance) + ".";
  AliasVariableMembers(ifc, port_prefix, conn_prefix, ctx_, arena_);
  DrivePathDelayedMembers(inst, binding.port_name, ifc, port_prefix, instance);
  auto alias_net = [&](std::string_view name) {
    auto* alias = arena_.Create<std::string>(port_prefix + std::string(name));
    std::string target = conn_prefix + std::string(name);
    ctx_.AliasNet(*alias, target);
    ctx_.AliasVariable(*alias, target);
  };
  for (const auto& net : ifc->nets) alias_net(net.name);
  for (const RtlirPort& ifc_port : ifc->ports) alias_net(ifc_port.name);
  for (const ModuleItem* cb : ifc->clocking_blocks) {
    if (cb->name.empty()) continue;
    auto* alias =
        arena_.Create<std::string>(port_prefix + std::string(cb->name));
    std::string target = conn_prefix + std::string(cb->name);
    ctx_.AcquireClockingManager().AddBlockAlias(*alias, target);
    ctx_.AliasVariable(*alias, target);
  }
}

struct PortConnectionPath {
  const std::string& inst_prefix;
  const std::string& inst_seg;
  std::string_view port_name;
  const Expr* connection;
};

static void NameInterconnectPath(const PortConnectionPath& path,
                                 RtlirContAssign& ca) {
  ca.interconnect_load = SdfHierName(path.inst_prefix + path.inst_seg +
                                     std::string(path.port_name));
  if (path.connection->kind != ExprKind::kIdentifier) {
    return;
  }
  ca.interconnect_source =
      SdfHierName(path.inst_prefix + std::string(path.connection->text));
}

struct UnpackedDimShape {
  int64_t lo = 0;
  uint32_t size = 0;
  bool descending = false;

  [[nodiscard]] int64_t AddressAt(uint32_t position) const {
    return descending ? lo + size - 1 - position : lo + position;
  }
};

static bool ConnectionDimShape(const Expr* conn, SimContext& ctx, Arena& arena,
                               UnpackedDimShape& out) {
  size_t depth = 0;
  const Expr* root = conn;
  while (root->kind == ExprKind::kSelect && root->index_end == nullptr) {
    root = root->base;
    ++depth;
  }
  std::string_view key = ArrayRootKey(root, arena);
  const ArrayInfo* info = key.empty() ? nullptr : ctx.FindArrayInfo(key);
  if (info == nullptr || info->is_dynamic) return false;
  if (info->dim_sizes.empty()) {
    out = {info->lo, info->size, info->is_descending};
    return depth == 0;
  }
  if (depth >= info->dim_sizes.size()) return false;
  out = {info->dim_los[depth], info->dim_sizes[depth],
         info->dim_descending[depth]};
  return true;
}

static std::optional<UnpackedDimShape> ShapeWhereInstanceStands(
    const RtlirModuleInst& inst, const Expr* connection,
    const std::string& inst_prefix, SimContext& ctx, Arena& arena) {
  Process stand_in;
  stand_in.stand_in = true;
  stand_in.inst_prefix = inst_prefix;
  stand_in.gen_prefixes.assign(inst.gen_block_prefixes.begin(),
                               inst.gen_block_prefixes.end());
  CallerStandIn in_block(&stand_in, ctx);
  GenBlockConstFrame loop_consts(inst.gen_block_consts, ctx, arena);
  UnpackedDimShape shape;
  if (!ConnectionDimShape(connection, ctx, arena, shape)) return std::nullopt;
  return shape;
}

static Expr* MakeElementSelect(Expr* base, int64_t address, Arena& arena) {
  auto* index = arena.Create<Expr>();
  index->kind = ExprKind::kIntegerLiteral;
  index->int_val = static_cast<uint32_t>(address);
  auto* select = arena.Create<Expr>();
  select->kind = ExprKind::kSelect;
  select->base = base;
  select->index = index;
  return select;
}

struct ArrayPortAlias {
  std::string local;
  std::string target;
  UnpackedDimShape port_shape;
  UnpackedDimShape conn_shape;
};

static std::string ArrayElementName(const std::string& name, int64_t address) {
  return name + "[" + std::to_string(static_cast<uint32_t>(address)) + "]";
}

static void AliasArrayPortElements(const ArrayPortAlias& a, SimContext& ctx,
                                   Arena& arena) {
  for (uint32_t p = 0; p < a.port_shape.size; ++p) {
    const std::string& local_key = *arena.Create<std::string>(
        ArrayElementName(a.local, a.port_shape.AddressAt(p)));
    std::string target = ArrayElementName(a.target, a.conn_shape.AddressAt(p));
    ctx.AliasVariable(local_key, target);
    ctx.AliasNet(local_key, target);
  }
}

static RtlirContAssign PortBindingAssign(const RtlirModuleInst& inst) {
  RtlirContAssign ca;
  ca.gen_block_consts = inst.gen_block_consts;
  ca.gen_block_prefixes = inst.gen_block_prefixes;
  return ca;
}

static std::vector<RtlirContAssign> AssignsToElements(
    const RtlirContAssign& pattern, const std::string& array,
    const UnpackedDimShape& shape, Arena& arena) {
  std::vector<RtlirContAssign> assigns(shape.size, pattern);
  for (uint32_t p = 0; p < shape.size; ++p) {
    assigns[p].lhs = MakeElementSelect(MakeLocalPortId(array, arena),
                                       shape.AddressAt(p), arena);
  }
  return assigns;
}

bool Lowerer::LowerArrayPortBinding(const RtlirModuleInst& inst,
                                    const RtlirPortBinding& binding,
                                    const std::string& inst_seg,
                                    bool from_program) {
  const RtlirPort* port = FindChildPort(inst, binding.port_name);
  if (port == nullptr || port->num_unpacked_dims != 1 ||
      port->unpacked_dims.size() != 1) {
    return false;
  }
  const RtlirUnpackedDim& dim = port->unpacked_dims.front();
  UnpackedDimShape port_shape{dim.Low(), dim.Size(), dim.left > dim.right};
  std::string local = inst_seg + std::string(binding.port_name);
  if (binding.unconnected) {
    RtlirContAssign whole = PortBindingAssign(inst);
    whole.rhs = binding.connection;
    whole.width = port->width;
    std::ranges::for_each(
        AssignsToElements(whole, local, port_shape, arena_),
        [this](const RtlirContAssign& ca) { LowerContAssign(ca, false); });
    return true;
  }
  const std::optional<UnpackedDimShape> kConnShape = ShapeWhereInstanceStands(
      inst, binding.connection, inst_prefix_, ctx_, arena_);
  if (!kConnShape || kConnShape->size != port_shape.size) return false;
  if (binding.direction == Direction::kInout ||
      binding.direction == Direction::kRef) {
    if (binding.connection->kind == ExprKind::kIdentifier) {
      AliasArrayPortElements(
          {inst_prefix_ + local,
           GenBlockObjectKey(inst_prefix_, inst.gen_block_prefixes,
                             binding.connection->text, ctx_),
           port_shape, *kConnShape},
          ctx_, arena_);
    }
    return true;
  }
  bool input = binding.direction == Direction::kInput;
  for (uint32_t p = 0; p < port_shape.size; ++p) {
    Expr* local_elem = MakeElementSelect(MakeLocalPortId(local, arena_),
                                         port_shape.AddressAt(p), arena_);
    Expr* conn_elem =
        MakeElementSelect(binding.connection, kConnShape->AddressAt(p), arena_);
    RtlirContAssign ca = PortBindingAssign(inst);
    ca.lhs = input ? local_elem : conn_elem;
    ca.rhs = input ? conn_elem : local_elem;
    ca.width = port->width;
    LowerContAssign(ca, from_program && !input);
  }
  return true;
}

struct InoutJoinScope {
  SimContext& ctx;
  Arena& arena;
  std::string local_prefix;
  const std::string& parent_prefix;
  const RtlirModuleInst& inst;
  std::unordered_map<std::string_view, std::string_view>& joins;
};

static void AliasArrayStorage(const std::string& local,
                              const std::string& target, SimContext& ctx,
                              Arena& arena) {
  ctx.AliasQueue(local, target);
  ctx.AliasAssocArray(local, target);
  const std::vector<std::string> kInner = ElementQueueNames(local, ctx);
  const std::vector<std::string> kOuter = ElementQueueNames(target, ctx);
  for (size_t i = 0; i < std::min(kInner.size(), kOuter.size()); ++i) {
    const std::string& key = *arena.Create<std::string>(kInner[i]);
    ctx.AliasVariable(key, kOuter[i]);
    ctx.AliasQueue(key, kOuter[i]);
  }
}

static void JoinInoutPortBinding(const RtlirPortBinding& binding,
                                 const std::string& connection,
                                 const InoutJoinScope& scope) {
  const std::string& local = *scope.arena.Create<std::string>(
      scope.local_prefix + std::string(PortStorageName(binding)));
  const std::string& target = *scope.arena.Create<std::string>(connection);
  auto [joined, fresh] = scope.joins.try_emplace(local, target);
  if (!fresh) {
    scope.ctx.AliasVariable(target, joined->second);
    scope.ctx.AliasNet(target, joined->second);
    return;
  }
  scope.ctx.AliasVariable(local, target);
  scope.ctx.AliasNet(local, target);
  AliasArrayStorage(local, target, scope.ctx, scope.arena);
}

static void LinkOrJoinSharedPortBinding(const RtlirPortBinding& binding,
                                        const InoutJoinScope& scope,
                                        bool link) {
  std::string local =
      scope.local_prefix + std::string(PortStorageName(binding));
  if (binding.connection->kind != ExprKind::kIdentifier) {
    if (binding.direction != Direction::kInout) return;
    JoinInoutPortBits(*binding.connection, *scope.ctx.FindNet(local),
                      scope.parent_prefix, scope.inst.gen_block_prefixes,
                      scope.ctx);
    return;
  }
  std::string target =
      GenBlockObjectKey(scope.parent_prefix, scope.inst.gen_block_prefixes,
                        binding.connection->text, scope.ctx);
  Net* outer = link ? scope.ctx.FindNet(target) : nullptr;
  if (outer == nullptr) {
    JoinInoutPortBinding(binding, target, scope);
    return;
  }
  Net& inner = *scope.ctx.FindNet(local);
  std::string load = SdfHierName(local);
  std::string source = SdfHierName(target);
  LinkInoutPortNets({*outer, inner, scope.parent_prefix, scope.local_prefix,
                     std::move(local), std::move(source), std::move(load)},
                    scope.ctx);
}

static void BindCheckerClockvarFormal(const RtlirModuleInst& inst,
                                      const RtlirPortBinding& binding,
                                      const std::string& parent_prefix,
                                      const std::string& formal_name,
                                      SimContext& ctx) {
  const Expr* actual = binding.connection;
  if (inst.resolved == nullptr || !inst.resolved->is_checker ||
      actual->kind != ExprKind::kMemberAccess || actual->is_scope_resolution ||
      actual->lhs->kind != ExprKind::kIdentifier) {
    return;
  }
  ctx.AcquireClockingManager().BindCheckerFormal(
      ctx.FindVariable(formal_name),
      parent_prefix + std::string(actual->lhs->text),
      std::string(actual->rhs->text));
}

static uint32_t InputPortAssignWidth(const RtlirPortBinding& binding,
                                     const std::string& port_name,
                                     SimContext& ctx) {
  return ctx.IsStringVariable(port_name) ? 0 : binding.width;
}

static Expr* LocalPortExpr(const RtlirPortBinding& binding,
                           const std::string& inst_seg, Arena& arena) {
  if (binding.port_expr != nullptr) {
    return QualifiedPortExpr(binding.port_expr, inst_seg, arena);
  }
  return MakeLocalPortId(inst_seg + std::string(binding.port_name), arena);
}

static void RegisterActualEndPoint(const Expr* connection, const Expr* actual,
                                   const std::string& parent_prefix,
                                   SimContext& ctx, Arena& arena) {
  std::string ep_name(ctx.FindSequenceInstanceEndpoint(connection));
  if (ep_name.empty() && connection->kind == ExprKind::kIdentifier) {
    ep_name = "__seq_" + std::string(connection->text);
  }
  const auto* key = arena.Create<std::string>(parent_prefix + ep_name);
  if (ctx.FindVariable(*key) == nullptr) return;
  ctx.RegisterSequenceInstanceEndpoint(actual, *key);
}

static void RecordCheckerActuals(const RtlirModuleInst& inst,
                                 const std::string& parent_prefix,
                                 const std::string& inst_prefix,
                                 SimContext& ctx, Arena& arena) {
  if (!inst.resolved->is_checker) return;
  ActualsByFormal actuals;
  for (const RtlirPortBinding& binding : inst.port_bindings) {
    Expr* actual =
        ActualInInstantiatingScope(binding.connection, parent_prefix, arena);
    actuals[binding.port_name] = actual;
    if (binding.connection != nullptr) {
      RegisterActualEndPoint(binding.connection, actual, parent_prefix, ctx,
                             arena);
    }
  }
  ctx.RegisterCheckerActuals(inst_prefix, std::move(actuals));
}

void Lowerer::LowerPortBindings(const RtlirModuleInst& inst,
                                bool from_program) {
  std::string inst_seg = std::string(inst.inst_name) + ".";
  RecordCheckerActuals(inst, inst_prefix_, inst_prefix_ + inst_seg, ctx_,
                       arena_);
  RecordCheckerInstanceScopes(inst, inst_seg);
  std::unordered_map<std::string_view, std::string_view> inout_joins;
  for (const auto& binding : inst.port_bindings) {
    if (TryAliasInterfacePort(inst, binding)) continue;
    if (!IsConnectablePortBinding(inst, binding, inst_seg, ctx_)) continue;
    if (LowerArrayPortBinding(inst, binding, inst_seg, from_program)) continue;

    Expr* local_id = LocalPortExpr(binding, inst_seg, arena_);

    if (binding.direction == Direction::kInout ||
        binding.direction == Direction::kRef ||
        BoundPortType(inst, binding) == DataTypeKind::kEvent) {
      LinkOrJoinSharedPortBinding(binding,
                                  {ctx_, arena_, inst_prefix_ + inst_seg,
                                   inst_prefix_, inst, inout_joins},
                                  interconnect_annotatable_);
      continue;
    }

    if (binding.direction == Direction::kInput) {
      std::string port_name =
          inst_prefix_ + inst_seg + std::string(binding.port_name);
      BindCheckerClockvarFormal(inst, binding, inst_prefix_, port_name, ctx_);
      RtlirContAssign ca = PortBindingAssign(inst);
      ca.lhs = local_id;
      ca.rhs = binding.connection;
      ca.width = InputPortAssignWidth(binding, port_name, ctx_);
      NameInterconnectPath(
          {inst_prefix_, inst_seg, binding.port_name, binding.connection}, ca);
      RecordInputPortSource(binding, port_name, inst_prefix_, ctx_);
      LowerContAssign(ca, false);
      continue;
    }

    if (!IsDrivableOutputConnection(binding.connection->kind)) continue;
    RtlirContAssign ca = PortBindingAssign(inst);
    ca.lhs = binding.connection;
    ca.rhs = local_id;
    ca.width = binding.width;
    ca.module_path_port =
        inst_prefix_ + inst_seg + std::string(binding.port_name);
    path_delayed_ports_.insert(ca.module_path_port);
    LowerContAssign(ca, from_program || inst.resolved->is_checker);
  }
}

}  // namespace delta
