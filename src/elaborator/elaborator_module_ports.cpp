#include <algorithm>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/net_data_type.h"
#include "elaborator/net_drivers.h"
#include "elaborator/port_expression.h"
#include "elaborator/referenced_enumerations.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_io_decl.h"
#include "elaborator/storage_shape.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_param_scope_prefix.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/uwire_drivers.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static void CheckDuplicateExplicitPortNames(const ModuleDecl* decl,
                                            DiagEngine& diag) {
  std::unordered_set<std::string_view> explicit_names;
  for (const auto& port : decl->ports) {
    if (port.is_explicit_named && !explicit_names.insert(port.name).second) {
      diag.Error(port.loc, std::format("duplicate port name '.{}'", port.name),
                 Subclause("23.2.2.1"));
    }
  }
}

static void CheckDuplicateAnsiPortNames(
    const ModuleDecl* decl,
    std::unordered_set<std::string_view>& ansi_port_names, DiagEngine& diag) {
  std::unordered_set<std::string_view> port_names;
  for (const auto& port : decl->ports) {
    if (!port.is_explicit_named) ansi_port_names.insert(port.name);
    if (!port_names.insert(port.name).second) {
      diag.Error(port.loc, std::format("duplicate port name '{}'", port.name),
                 Subclause("23.2.2.2"));
    }
  }
}

static void CheckDuplicatePortNames(
    const ModuleDecl* decl,
    std::unordered_set<std::string_view>& ansi_port_names, DiagEngine& diag) {
  if (decl->is_non_ansi_ports) {
    CheckDuplicateExplicitPortNames(decl, diag);
  } else {
    CheckDuplicateAnsiPortNames(decl, ansi_port_names, diag);
  }
}

static std::string_view DirectionBeforePort(Direction direction) {
  switch (direction) {
    case Direction::kInout:
      return "inout ";
    case Direction::kRef:
      return "ref ";
    default:
      return "";
  }
}

static void ValidatePortDefaultValue(const PortDecl& port, bool is_non_ansi,
                                     const TypedefMap& typedefs,
                                     DiagEngine& diag) {
  if (port.direction != Direction::kInput) {
    diag.Error(port.loc,
               std::format("default value on {}port '{}'; defaults are "
                           "only allowed on input ports",
                           DirectionBeforePort(port.direction), port.name),
               Subclause("23.2.2.4"));
  }
  if (is_non_ansi) {
    diag.Error(port.loc,
               std::format("default value on port '{}'; defaults are "
                           "only allowed with ANSI-style port "
                           "declarations",
                           port.name),
               Subclause("23.2.2.4"));
  }
  if (port.data_type.is_interconnect) {
    diag.Error(
        port.loc,
        std::format("default value on interconnect port '{}'", port.name),
        Subclause("23.2.2.4"));
  }
  if (!port.unpacked_dims.empty() ||
      !IsSingularType(port.data_type, typedefs)) {
    diag.Error(
        port.loc,
        std::format("default value on non-singular port '{}'", port.name),
        Subclause("23.2.2.4"));
  }
}

static void ValidatePortAssignment(const PortDecl& port, bool port_is_var,
                                   bool is_non_ansi, const TypedefMap& typedefs,
                                   DiagEngine& diag) {
  if (port.direction != Direction::kOutput) {
    ValidatePortDefaultValue(port, is_non_ansi, typedefs, diag);
    return;
  }
  if (port_is_var) return;
  diag.Error(port.loc,
             std::format("initializer on output port '{}', which is a net and "
                         "no variable; only a variable output port may be "
                         "initialized",
                         port.name),
             Subclause("23.2.2.2"));
}

static std::vector<Expr*> PortDims(const PortDecl& port,
                                   const TypeShapeTables& shapes) {
  return WithTypedefDims(port.data_type, port.unpacked_dims, shapes).dims;
}

static void ComputePortUnpackedDims(const PortDecl& port, RtlirPort& rp,
                                    const ScopeMap& scope,
                                    const TypeShapeTables& shapes,
                                    DiagEngine& diag) {
  const std::vector<Expr*> kDims = PortDims(port, shapes);
  for (const Expr* dim : kDims) {
    if (!IsFixedSizeUnpackedDim(dim, shapes)) continue;
    auto folded = FoldUnpackedDimBounds(dim, scope);
    if (!folded) {
      diag.Error(port.loc,
                 std::format("unpacked dimension of port '{}' is not a "
                             "constant expression",
                             port.name),
                 Subclause("7.4.2"));
      continue;
    }
    rp.unpacked_dims.push_back(*folded);
    rp.unpacked_dim_sizes.push_back(folded->Size());
  }
  rp.num_unpacked_dims = static_cast<uint32_t>(kDims.size());
}

static bool RejectIllegalPortType(const PortDecl& port, DiagEngine& diag) {
  if (port.data_type.kind == DataTypeKind::kChandle) {
    diag.ErrorOnce(port.loc, "chandle cannot be used as a port type",
                   Subclause("6.14"));
    return true;
  }
  if (port.data_type.kind == DataTypeKind::kVirtualInterface) {
    diag.Error(port.loc, "virtual interface cannot be used as a port type",
               Subclause("25.9"));
    return true;
  }
  return false;
}

static void DiagnoseMissingNonAnsiPortDirection(const PortDecl& port,
                                                bool is_non_ansi,
                                                DiagEngine& diag) {
  if (is_non_ansi && !port.name.empty() && !port.is_explicit_named &&
      port.direction == Direction::kNone) {
    diag.Error(port.loc,
               std::format("port '{}' has no direction declaration in the "
                           "module body",
                           port.name),
               Subclause("23.2.2.1"));
  }
}

void ReportVariableAsInout(SourceLoc loc, std::string_view name,
                           DiagEngine& diag) {
  diag.Error(loc,
             std::format("variable data type is not permitted on "
                         "inout port '{}'",
                         name),
             Subclause("23.3.3.2"));
}

static void DiagnosePortTypeConstraints(const PortDecl& port, bool port_is_var,
                                        DiagEngine& diag) {
  if (port.is_explicit_named) return;
  if (port.data_type.is_interconnect && port.data_type.is_signed) {
    diag.Error(port.loc,
               std::format("interconnect port '{}' shall not be declared "
                           "signed",
                           port.name),
               Subclause("23.2.2.3"));
  }
  if (port.direction == Direction::kInout && port_is_var)
    ReportVariableAsInout(port.loc, port.name, diag);
  if (port.direction == Direction::kRef && !port_is_var) {
    diag.Error(port.loc,
               std::format("ref port '{}' is declared with a net type; a ref "
                           "port is a variable",
                           port.name),
               Subclause("23.2.2.3"));
  }
}

static bool PortDataTypeIsJudgedByNetRules(const DataType& dtype) {
  return IsIntegralType(dtype.kind) || dtype.kind == DataTypeKind::kStruct ||
         dtype.kind == DataTypeKind::kUnion;
}

struct PortElabContext {
  const TypedefMap& typedefs;
  const ScopeMap& param_scope;
  std::unordered_set<std::string_view>& complete_ports;
  std::unordered_map<std::string_view, PartialPort>& partial_ports;
  std::unordered_set<std::string_view>& signed_ports;
  DiagEngine& diag;
  Arena& arena;
  RtlirModule* mod;
  const TypeShapeTables& shapes;
  const NetTypeNames& net_types;
  const std::unordered_set<std::string_view>& nettype_names;
  const std::unordered_map<std::string_view, std::string_view>& resolve_funcs;
  const std::function<void(const PortDecl&)>& declare_variable_size;
  const std::function<void(const PortDecl&, const RtlirPort&)>& register_net;
};

static bool DeclareVariableSizePortObject(const ModuleDecl* decl,
                                          const PortDecl& port,
                                          const RtlirPort& rp,
                                          const PortElabContext& ctx) {
  if (decl->decl_kind == ModuleDeclKind::kChecker || !rp.is_var ||
      rp.is_interface_port || port.port_expr != nullptr) {
    return false;
  }
  if (std::ranges::all_of(PortDims(port, ctx.shapes), [&](const Expr* dim) {
        return IsFixedSizeUnpackedDim(dim, ctx.shapes);
      })) {
    return false;
  }
  ctx.declare_variable_size(port);
  return true;
}

static const DataType* PackedArrayTypeOf(const PortDecl& port,
                                         const PortElabContext& ctx) {
  const DataType* aggregate = ResolvedAggregateType(
      port.data_type, ctx.typedefs, ctx.param_scope, ctx.arena);
  return aggregate != nullptr ? aggregate : &port.data_type;
}

static const DataType* ResolvedPortAggregate(const ModuleDecl* decl,
                                             const PortDecl& port,
                                             const RtlirPort& rp,
                                             const PortElabContext& ctx) {
  if (decl->is_non_ansi_ports || decl->decl_kind == ModuleDeclKind::kChecker ||
      rp.is_interface_port || port.port_expr != nullptr ||
      !port.unpacked_dims.empty() ||
      port.data_type.packed_dim_left != nullptr) {
    return nullptr;
  }
  return ResolvedAggregateType(port.data_type, ctx.typedefs, ctx.param_scope,
                               ctx.arena);
}

static void DeclareAggregatePortVariable(const PortDecl& port,
                                         const RtlirPort& rp,
                                         const DataType* aggregate,
                                         const PortElabContext& ctx) {
  RtlirVariable var;
  var.name = port.name;
  var.loc = port.loc;
  var.width = rp.width;
  var.is_4state = Is4stateType(port.data_type, ctx.typedefs);
  var.is_signed = IsSignedType(port.data_type, ctx.typedefs);
  var.init_expr = rp.init_value;
  var.elem_type_kind = port.data_type.kind;
  var.decl_kind = port.data_type.kind;
  var.dtype = aggregate;
  var.storage = rp.storage;
  var.written_type = &port.data_type;
  ctx.mod->variables.push_back(var);
}

static void LayOutAggregatePort(const ModuleDecl* decl, const PortDecl& port,
                                RtlirPort& rp, const PortElabContext& ctx) {
  const DataType* aggregate = ResolvedPortAggregate(decl, port, rp, ctx);
  if (aggregate == nullptr) return;
  if (rp.is_var) {
    DeclareAggregatePortVariable(port, rp, aggregate, ctx);
    return;
  }
  rp.dtype = aggregate;
}

static void LayOutPortObject(const ModuleDecl* decl, const PortDecl& port,
                             RtlirPort& rp, const PortElabContext& ctx) {
  if (!DeclareVariableSizePortObject(decl, port, rp, ctx))
    LayOutAggregatePort(decl, port, rp, ctx);
}

static bool NamesNettype(const PortDecl& port, const PortElabContext& ctx) {
  return port.data_type.kind == DataTypeKind::kNamed &&
         ctx.nettype_names.contains(NamedTypeKey(port.data_type));
}

static bool NettypeStandsAlone(const PortDecl& port,
                               const PortElabContext& ctx) {
  return NamesNettype(port, ctx) && !port.has_explicit_var &&
         port.data_type.net_keyword == DataTypeKind::kImplicit;
}

static void TakeNettype(const PortDecl& port, const PortElabContext& ctx,
                        RtlirPort& rp) {
  rp.nettype_name = *ctx.nettype_names.find(NamedTypeKey(port.data_type));
  const auto kFunc = ctx.resolve_funcs.find(rp.nettype_name);
  if (kFunc != ctx.resolve_funcs.end()) rp.resolve_func = kFunc->second;
}

static void ValidateNetPortDataType(const ModuleDecl* decl,
                                    const PortDecl& port, bool port_is_var,
                                    const PortElabContext& ctx) {
  if (decl->decl_kind == ModuleDeclKind::kChecker) return;
  if (port_is_var || NettypeStandsAlone(port, ctx)) return;
  ValidateNetDataTypeIs4State(port.data_type, ctx.net_types, ctx.diag,
                              port.loc);
}

static void TrackNonAnsiPortType(const ModuleDecl* decl, const PortDecl& port,
                                 const PortElabContext& ctx) {
  if (!decl->is_non_ansi_ports || port.name.empty() ||
      port.direction == Direction::kNone) {
    return;
  }
  if (port.data_type.kind != DataTypeKind::kImplicit || port.has_explicit_var) {
    ctx.complete_ports.insert(port.name);
  } else {
    ctx.partial_ports[port.name] = {
        .direction = port.direction,
        .width = EvalTypeWidth(port.data_type, ctx.typedefs, ctx.param_scope),
        .ranges = PackedRangesOf(port.data_type, ctx.param_scope)};
    if (port.data_type.is_signed) ctx.signed_ports.insert(port.name);
  }
}

static void SetPortWidth(const PortDecl& port, uint32_t width, RtlirPort& rp) {
  if (port.port_expr == nullptr) {
    rp.width = width;
    return;
  }
  if (!port.is_explicit_named) rp.selected_width = width;
}

static RtlirPort BuildRtlirPortBase(const PortDecl& port, bool port_is_var,
                                    uint32_t width, const ScopeMap& scope,
                                    DiagEngine& diag) {
  RtlirPort rp;
  rp.name = port.name;
  rp.is_explicit_named = port.is_explicit_named;
  rp.attrs = ResolveAttributes(port.attrs, diag, scope);
  if (!port.is_explicit_named && port.port_expr != nullptr) rp.name = {};
  rp.direction = port.direction;
  rp.type_kind = port.data_type.kind;
  rp.has_data_type = port.formal_type == PropertyFormalType::kData;
  rp.declared_type = &port.data_type;
  SetPortWidth(port, width, rp);
  rp.port_expr = port.port_expr;
  rp.is_var = port_is_var;
  rp.is_interconnect = port.data_type.is_interconnect;
  if (!port_is_var) rp.net_type = WrittenNetType(port.data_type);
  if (port.direction == Direction::kOutput) {
    if (port_is_var) rp.init_value = port.default_value;
  } else {
    rp.default_value = port.default_value;
  }
  return rp;
}

static void ReportNonConstantPortSelects(const Expr* expr, SourceLoc loc,
                                         const ScopeMap& scope,
                                         DiagEngine& diag) {
  if (expr->kind == ExprKind::kConcatenation) {
    for (const Expr* each : expr->elements) {
      ReportNonConstantPortSelects(each, loc, scope, diag);
    }
    return;
  }
  for (; expr->kind == ExprKind::kSelect; expr = expr->base) {
    for (const Expr* bound : {expr->index, expr->index_end}) {
      if (bound != nullptr && !IsConstantExpr(bound, scope)) {
        diag.Error(loc,
                   "a port expression selects with an expression that is "
                   "not constant",
                   Subclause("A.1.3"));
      }
    }
  }
}

static RtlirPort ElaborateOnePort(const ModuleDecl* decl, const PortDecl& port,
                                  PortElabContext& ctx) {
  DiagnoseMissingNonAnsiPortDirection(port, decl->is_non_ansi_ports, ctx.diag);
  TrackNonAnsiPortType(decl, port, ctx);

  bool port_is_var = (!port.data_type.is_net && !NamesNettype(port, ctx)) ||
                     (decl->decl_kind == ModuleDeclKind::kChecker &&
                      !PortDataTypeIsJudgedByNetRules(port.data_type));
  if (port.default_value) {
    ValidatePortAssignment(port, port_is_var, decl->is_non_ansi_ports,
                           ctx.typedefs, ctx.diag);
    if (decl->decl_kind != ModuleDeclKind::kChecker &&
        !IsConstantExpr(port.default_value, ctx.param_scope)) {
      ctx.diag.Error(port.loc,
                     std::format("default value of port '{}' is not a "
                                 "constant expression",
                                 port.name),
                     Subclause("23.2.2.4"));
    }
  }

  DiagnosePortTypeConstraints(port, port_is_var, ctx.diag);
  ValidateNetPortDataType(decl, port, port_is_var, ctx);
  if (decl->is_non_ansi_ports && port.port_expr != nullptr) {
    ReportNonConstantPortSelects(port.port_expr, port.loc, ctx.param_scope,
                                 ctx.diag);
  }

  uint32_t width = EvalTypeWidth(port.data_type, ctx.typedefs, ctx.param_scope);
  RtlirPort rp =
      BuildRtlirPortBase(port, port_is_var, width, ctx.param_scope, ctx.diag);
  if (port.data_type.packed_dim_left != nullptr)
    rp.dtype = PackedArrayTypeOf(port, ctx);
  rp.is_signed = IsSignedAsAWhole(port.data_type, ctx.typedefs);
  rp.selected_is_signed = rp.is_signed;
  ComputePortUnpackedDims(port, rp, ctx.param_scope, ctx.shapes, ctx.diag);
  rp.bits_by_selects = BitsBySelects(port.data_type, port.unpacked_dims,
                                     ctx.shapes, ctx.param_scope);
  rp.storage = ctx.arena.Create<StorageShape>(StorageOf(
      {port.data_type, port.unpacked_dims}, {.tables = ctx.shapes,
                                             .constants = ctx.param_scope,
                                             .arena = ctx.arena}));
  if (NettypeStandsAlone(port, ctx)) TakeNettype(port, ctx, rp);
  rp.data_kind = ResolvedTypeKind(port.data_type, ctx.typedefs);
  rp.is_4state = PortNetType(port.data_type.kind) != NetType::kNone ||
                 Is4stateType(port.data_type, ctx.typedefs);
  rp.enum_type_name =
      EnumerationNamedBy(port.data_type, ctx.typedefs, ctx.arena).name;
  if (rp.enum_type_name.empty())
    rp.enum_type_name =
        RecordReferencedEnumeration(*ctx.mod, port.data_type,
                                    {.typedefs = ctx.typedefs,
                                     .constants = ctx.param_scope,
                                     .arena = ctx.arena});
  if (decl->decl_kind != ModuleDeclKind::kChecker && !port_is_var &&
      !port.data_type.is_interconnect &&
      port.data_type.net_keyword == DataTypeKind::kImplicit &&
      ctx.mod->default_nettype != NetType::kNone) {
    rp.net_type = ctx.mod->default_nettype;
  }
  rp.declared_net_type = rp.net_type;
  return rp;
}

static void ValidateFixedSizePortDims(const ModuleDecl* decl,
                                      const PortDecl& port, const RtlirPort& rp,
                                      const PortElabContext& ctx) {
  if (decl->decl_kind == ModuleDeclKind::kChecker ||
      (rp.is_var && !rp.is_interface_port)) {
    return;
  }
  if (std::ranges::all_of(port.unpacked_dims, [&](const Expr* dim) {
        return IsFixedSizeUnpackedDim(dim, ctx.shapes);
      })) {
    return;
  }
  ctx.diag.Error(
      port.loc,
      std::format("{} port '{}' takes fixed-size unpacked "
                  "dimensions alone; a dynamic, associative or "
                  "queue dimension belongs to a variable port",
                  rp.is_interface_port ? "interface" : "net", port.name),
      Subclause(decl->is_non_ansi_ports ? "A.2.3" : "A.1.3"));
}

static void FoldPortConstant(Arena& arena, const ScopeMap& scope, bool is_real,
                             Expr*& value) {
  if (value == nullptr) return;
  if (value->kind == ExprKind::kIntegerLiteral ||
      value->kind == ExprKind::kStringLiteral) {
    return;
  }
  if (is_real) {
    auto r = ConstEvalReal(value, scope);
    if (!r) return;
    auto* lit = arena.Create<Expr>();
    lit->kind = ExprKind::kRealLiteral;
    lit->real_val = *r;
    value = lit;
    return;
  }
  const bool kRounds = IsRealConstant(value);
  auto v = kRounds ? FoldRealValueAsInteger(value, scope)
                   : ConstEvalInt(value, scope);
  if (!v) return;
  auto* lit = arena.Create<Expr>();
  lit->kind = ExprKind::kIntegerLiteral;
  lit->int_val = static_cast<uint64_t>(*v);
  auto full = kRounds ? std::nullopt : ConstEvalFull(value, scope);
  if (full && !full->high_words.empty()) {
    std::string text =
        std::format("{}'{}h", full->width, full->is_signed ? "s" : "");
    for (auto word = full->high_words.rbegin(); word != full->high_words.rend();
         ++word) {
      text += std::format("{:016x}", *word);
    }
    text += std::format("{:016x}", static_cast<uint64_t>(full->value));
    lit->text = std::string_view(arena.AllocString(text.data(), text.size()),
                                 text.size());
  }
  value = lit;
}

static void FoldPortDefaultValue(Arena& arena, const ScopeMap& scope,
                                 RtlirPort& rp) {
  bool is_real = rp.data_kind == DataTypeKind::kReal ||
                 rp.data_kind == DataTypeKind::kShortreal ||
                 rp.data_kind == DataTypeKind::kRealtime;
  FoldPortConstant(arena, scope, is_real, rp.default_value);
  FoldPortConstant(arena, scope, is_real, rp.init_value);
}

static void ResizePortDims(const PortDecl& port, const ParamSizes& with,
                           RtlirPort& rp) {
  std::vector<RtlirUnpackedDim> dims;
  std::vector<uint32_t> sizes;
  const std::vector<Expr*> kDims = PortDims(port, with.shapes);
  for (const Expr* dim : kDims) {
    auto folded = FoldUnpackedDimBounds(dim, with.scope);
    if (!folded) return;
    dims.push_back(*folded);
    sizes.push_back(folded->Size());
  }
  rp.unpacked_dims = std::move(dims);
  rp.unpacked_dim_sizes = std::move(sizes);
}

static const PortDecl& DeclarationOfPort(const ModuleDecl& decl,
                                         const RtlirPort& rp) {
  return *std::ranges::find(
      decl.ports, rp.declared_type,
      [](const PortDecl& port) { return &port.data_type; });
}

void ResizeParamSizedPorts(const ModuleDecl& decl, RtlirModule& mod,
                           const ParamSizes& sizes, Arena& arena) {
  for (RtlirPort& rp : mod.ports) {
    const PortDecl& port = DeclarationOfPort(decl, rp);
    SetPortWidth(
        port, EvalTypeWidth(port.data_type, sizes.shapes.typedefs, sizes.scope),
        rp);
    ResizePortDims(port, sizes, rp);
    rp.bits_by_selects = BitsBySelects(port.data_type, port.unpacked_dims,
                                       sizes.shapes, sizes.scope);
    if (rp.init_value != nullptr) rp.init_value = port.default_value;
    if (rp.default_value != nullptr) rp.default_value = port.default_value;
    FoldPortDefaultValue(arena, sizes.scope, rp);
  }
}

static void TakeResizedPorts(const RtlirModule& inst_of,
                             std::vector<RtlirPortBinding>& bindings) {
  for (const RtlirPort& port : inst_of.ports) {
    for (RtlirPortBinding& binding : bindings) {
      if (binding.port_name != port.name) continue;
      if (port.name.empty() && binding.port_expr != port.port_expr) continue;
      binding.width = port.width;
      if (binding.takes_default) binding.connection = port.default_value;
    }
  }
}

void CarryResizedPortsToConnections(
    RtlirModule& mod, const std::unordered_set<const RtlirModule*>& resized) {
  for (RtlirModuleInst& child : mod.children) {
    if (child.resolved == nullptr) continue;
    if (resized.contains(child.resolved))
      TakeResizedPorts(*child.resolved, child.port_bindings);
    CarryResizedPortsToConnections(*child.resolved, resized);
  }
}

static bool BodyDeclaresObject(const ModuleDecl* decl, std::string_view name) {
  return std::any_of(decl->items.begin(), decl->items.end(),
                     [&](const ModuleItem* item) {
                       return (item->kind == ModuleItemKind::kNetDecl ||
                               item->kind == ModuleItemKind::kVarDecl) &&
                              item->name == name;
                     });
}

struct PortNetNameSets {
  std::unordered_set<std::string_view>& interconnects;
  std::unordered_set<std::string_view>& nets;
  UwireDrivers& uwire_drivers;
  std::unordered_set<std::string_view>& declared_interconnects;
  std::string_view unresolved_nettype;
};

static void RegisterPortNetNames(const ModuleDecl* decl, const PortDecl& port,
                                 const RtlirPort& rp, PortNetNameSets sets) {
  if (port.name.empty() || port.is_explicit_named) return;
  if (port.data_type.is_interconnect) {
    sets.interconnects.insert(port.name);
    sets.declared_interconnects.insert(port.name);
  }
  if (decl->decl_kind == ModuleDeclKind::kChecker || rp.is_var) return;
  if (decl->is_non_ansi_ports && BodyDeclaresObject(decl, port.name)) return;
  sets.nets.insert(port.name);
  if (rp.net_type == NetType::kUwire) sets.uwire_drivers.Declare(port.name);
  if (!sets.unresolved_nettype.empty()) {
    sets.uwire_drivers.DeclareUnresolved(
        port.name, {sets.unresolved_nettype, port.unpacked_dims.size()});
  }
}

static NamedEnumeration EnumerationOfPortObject(const PortDecl& obj,
                                                const RtlirPort& rp,
                                                const PortElabContext& ctx) {
  if (rp.enum_type_name.empty()) return {};
  const NamedEnumeration kNamed =
      EnumerationNamedBy(obj.data_type, ctx.typedefs, ctx.arena);
  if (kNamed.type == nullptr)
    return {.name = rp.enum_type_name, .type = &obj.data_type};
  return {.name = kNamed.name,
          .type = ctx.arena.Create<DataType>(*kNamed.type)};
}

static void DeclarePortExprObjects(const ModuleDecl* decl, RtlirModule* mod,
                                   PortElabContext& ctx) {
  for (const PortDecl& obj : decl->port_expr_objects) {
    if (BodyDeclaresObject(decl, obj.name)) {
      TrackNonAnsiPortType(decl, obj, ctx);
      continue;
    }
    RtlirPort rp = ElaborateOnePort(decl, obj, ctx);
    if (DeclareVariableSizePortObject(decl, obj, rp, ctx)) continue;
    const NamedEnumeration kEnumeration = EnumerationOfPortObject(obj, rp, ctx);
    ctx.register_net(obj, rp);
    if (rp.net_type != NetType::kNone) {
      RtlirNet net;
      net.name = obj.name;
      net.loc = obj.loc;
      net.net_type = rp.net_type;
      net.width = rp.width;
      net.dtype = rp.dtype;
      net.storage = rp.storage;
      net.written_type = &obj.data_type;
      net.bits_by_selects = rp.bits_by_selects;
      net.enum_type_name = kEnumeration.name;
      net.enum_type = kEnumeration.type;
      net.is_signed = rp.is_signed;
      net.is_4state = rp.is_4state;
      net.is_user_nettype = !rp.resolve_func.empty();
      net.resolve_func = rp.resolve_func;
      net.nettype_name = rp.nettype_name;
      mod->nets.push_back(net);
      continue;
    }
    RtlirVariable var;
    var.name = obj.name;
    var.loc = obj.loc;
    var.width = rp.width;
    var.is_signed = rp.is_signed;
    var.is_4state = Is4stateType(obj.data_type, ctx.typedefs);
    var.is_real = IsRealType(rp.data_kind);
    var.dtype = kEnumeration.type != nullptr ? kEnumeration.type : rp.dtype;
    var.storage = rp.storage;
    var.enum_type_name = kEnumeration.name;
    var.written_type = &obj.data_type;
    mod->variables.push_back(var);
  }
}

static Direction PortExprDirection(const ModuleDecl* decl, const Expr* expr) {
  while (expr->kind == ExprKind::kSelect) expr = expr->base;
  if (expr->kind == ExprKind::kConcatenation) {
    return expr->elements.empty() ? Direction::kNone
                                  : PortExprDirection(decl, expr->elements[0]);
  }
  if (expr->kind != ExprKind::kIdentifier) return Direction::kNone;
  for (const PortDecl& obj : decl->port_expr_objects) {
    if (obj.name == expr->text) return obj.direction;
  }
  return Direction::kNone;
}

static void RecordPortExprDecls(const ModuleDecl* decl, RtlirModule* mod) {
  for (const PortDecl& obj : decl->port_expr_objects) {
    mod->port_expr_decls.push_back({obj.name, obj.direction, obj.name});
  }
  for (const PortDecl& port : decl->ports) {
    if (port.port_expr == nullptr || port.name.empty()) continue;
    if (!decl->is_non_ansi_ports) {
      const bool kNamesOne = port.port_expr->kind == ExprKind::kIdentifier;
      mod->port_expr_decls.push_back(
          {port.name, port.direction,
           kNamesOne ? port.port_expr->text : std::string_view{}});
      continue;
    }
    if (port.direction == Direction::kNone) continue;
    const bool kRecorded = std::ranges::any_of(
        mod->port_expr_decls,
        [&](const RtlirIoDecl& io) { return io.name == port.name; });
    if (!kRecorded) {
      mod->port_expr_decls.push_back({port.name, port.direction, port.name});
    }
  }
}

static bool PortTypeIsArray(
    const DataType& dtype, const TypedefMap& typedefs,
    const std::unordered_map<std::string_view, std::vector<Expr*>>&
        typedef_dims) {
  if (dtype.packed_dim_left != nullptr) return true;
  std::vector<std::string_view> names;
  FollowTypedefs(dtype, typedefs, names);
  return std::ranges::any_of(names, [&](std::string_view name) {
    auto it = typedefs.find(name);
    return typedef_dims.contains(name) ||
           (it != typedefs.end() && it->second.packed_dim_left != nullptr);
  });
}

static DataTypeKind KindJudgedOf(const RtlirPort& port, const DataType& element,
                                 const TypedefMap& typedefs) {
  const bool kHasMembers = port.data_kind == DataTypeKind::kStruct ||
                           port.data_kind == DataTypeKind::kUnion;
  if (!kHasMembers || IsAggregateType(element, typedefs)) return port.data_kind;
  return port.is_4state ? DataTypeKind::kLogic : DataTypeKind::kBit;
}

static void TakeExprType(const ExprTypeScope& scope, RtlirPort& port) {
  const std::optional<UnpackedArrayType> kFound =
      ExprSelfArrayType(port.port_expr, scope);
  if (!kFound) return;
  port.expr_type = scope.arena.Create<DataType>(kFound->element);
  port.expr_dims = kFound->dims;
  const DataType kElement =
      WithTypedefDims(kFound->element, kFound->dims, *scope.array_tables)
          .element;
  port.data_kind = ResolvedTypeKind(kElement, scope.typedefs);
  port.width = port.data_kind == DataTypeKind::kNamed
                   ? kClassMemberHandleWidth
                   : EvalTypeWidth(kElement, scope.typedefs, scope.constants);
  port.is_signed = IsSignedType(kElement, scope.typedefs);
  port.is_4state = Is4stateType(kElement, scope.typedefs);
  port.type_is_array = PortTypeIsArray(kElement, scope.typedefs,
                                       scope.array_tables->typedef_dims);
  if (port.is_explicit_named || port.net_type == NetType::kNone)
    port.type_kind = KindJudgedOf(port, kElement, scope.typedefs);
}

struct NetTypes {
  NetType now;
  NetType declared;
};

static std::optional<NetTypes> NetTypesOf(std::string_view name,
                                          const RtlirModule& mod) {
  auto net = std::ranges::find(mod.nets, name, &RtlirNet::name);
  if (net != mod.nets.end()) {
    const bool kRetyped = net->retyped_from != NetType::kNone;
    return NetTypes{.now = net->net_type,
                    .declared = kRetyped ? net->retyped_from : net->net_type};
  }
  auto port = std::ranges::find_if(mod.ports, [&](const RtlirPort& each) {
    return each.Declares(name) && each.net_type != NetType::kNone;
  });
  if (port == mod.ports.end()) return std::nullopt;
  return NetTypes{.now = port->net_type, .declared = port->declared_net_type};
}

static NetType OfBoth(NetType one, NetType other) {
  return one == other ? one : NetType::kWire;
}

static void TakeNetType(const RtlirModule& mod, RtlirPort& port) {
  std::optional<NetTypes> all;
  for (std::string_view name : ObjectsNamedIn(port.port_expr)) {
    const std::optional<NetTypes> kOne = NetTypesOf(name, mod);
    if (!kOne || kOne->now == NetType::kInterconnect) return;
    all = all ? NetTypes{.now = OfBoth(all->now, kOne->now),
                         .declared = OfBoth(all->declared, kOne->declared)}
              : *kOne;
  }
  if (!all) return;
  port.is_var = false;
  port.net_type = all->now;
  port.declared_net_type = all->declared;
}

static bool HasExpressionPorts(const RtlirModule& mod) {
  return std::ranges::any_of(mod.ports, [](const RtlirPort& port) {
    return port.port_expr != nullptr;
  });
}

void Elaborator::TypePortsByTheirExpressions(RtlirModule& mod) {
  if (!HasExpressionPorts(mod)) return;
  InExprTypeScope(mod, [&](const ExprTypeScope& scope) {
    for (RtlirPort& port : mod.ports) {
      if (port.port_expr == nullptr) continue;
      TakeExprType(scope, port);
      if (port.is_explicit_named) TakeNetType(mod, port);
    }
  });
}

static bool NamesAVariable(std::string_view name, const RtlirModule& mod) {
  return std::ranges::contains(mod.variables, name, &RtlirVariable::name) ||
         std::ranges::any_of(mod.ports, [&](const RtlirPort& port) {
           return port.Declares(name) && port.is_var;
         });
}

static bool NamesANet(std::string_view name, const RtlirModule& mod) {
  return FindSignalNetType(name, &mod) != NetType::kNone;
}

static void JudgeExpressionPort(const RtlirPort& port, const RtlirModule& mod,
                                DiagEngine& diag) {
  bool over_a_net = false;
  bool over_a_variable = false;
  for (std::string_view name : ObjectsNamedIn(port.port_expr)) {
    over_a_net = over_a_net || NamesANet(name, mod);
    over_a_variable = over_a_variable || NamesAVariable(name, mod);
  }
  if (port.direction == Direction::kInout && over_a_variable)
    ReportVariableAsInout(port.loc, port.name, diag);
  if (port.direction == Direction::kRef && over_a_net) {
    diag.Error(port.loc,
               std::format("ref port '{}' stands for a net; a ref port is a "
                           "variable",
                           port.name),
               Subclause("23.2.2.2"));
  }
}

void Elaborator::SettleExpressionPorts(const ModuleDecl& decl,
                                       RtlirModule& mod) {
  TypePortsByTheirExpressions(mod);
  for (const RtlirPort& port : mod.ports) {
    if (port.port_expr == nullptr) continue;
    if (std::optional<NetParts> parts =
            PartsOfNets(port.port_expr, NamingIn(mod)))
      uwire_drivers_.EveryNet().StandFor(port.port_expr, std::move(*parts));
  }
  if (decl.is_non_ansi_ports) return;
  for (const RtlirPort& port : mod.ports) {
    if (port.is_explicit_named) JudgeExpressionPort(port, mod, diag_);
  }
}

void Elaborator::RetypeExpressionPorts(RtlirModule& mod,
                                       const TypeShapeTables& own) {
  const GenerateScopeSaver kNoBlocks(*this);
  TypedefMap outer_types = std::exchange(typedefs_, own.typedefs);
  auto outer_dims = std::exchange(td_array_dims_, own.typedef_dims);
  module_decl_path_.push_back(mod.decl);
  TypePortsByTheirExpressions(mod);
  module_decl_path_.pop_back();
  typedefs_ = std::move(outer_types);
  td_array_dims_ = std::move(outer_dims);
}

static void ResolvePortTypeRefs(const std::vector<PortDecl>& ports,
                                const TypeRefResolver& resolve, Arena& arena) {
  std::vector<ProceduralLocal> arrays;
  for (const auto& port : ports) {
    auto& written = const_cast<PortDecl&>(port);
    const std::vector<Expr*> kTaken =
        resolve(written.data_type, port.loc, arrays);
    TakeOperandDims(kTaken, written.data_type, written.unpacked_dims);
    ResolveTypeRefIndexDims(
        port.unpacked_dims,
        [&](DataType& type) { resolve(type, port.loc, arrays); }, arena);
    if (!port.unpacked_dims.empty())
      arrays.push_back({port.name, &port.data_type, &port.unpacked_dims});
  }
}

void Elaborator::ElaboratePorts(const ModuleDecl* decl, RtlirModule* mod) {
  const TypeShapeTables kShapes{typedefs_, td_array_dims_, class_names_};
  const BodyParamsAhead kBodyParams(*decl, *mod, kShapes, BuildParamScope(mod),
                                    arena_);
  const ScopeMap kParamScope = BuildParamScope(mod);

  CheckDuplicatePortNames(decl, ansi_port_names_, diag_);
  ReportDirectionsOfInterfacePorts(*decl);

  const NetTypeNames kNetTypes =
      ObjectAwareNetTypeNames(typedefs_, class_names_, mod, unit_);
  const std::function<void(const PortDecl&)> kDeclareVariableSize =
      [&](const PortDecl& port) { DeclareVariableSizePort(port, mod); };
  const std::function<void(const PortDecl&, const RtlirPort&)> kRegisterNet =
      [&](const PortDecl& port, const RtlirPort& rp) {
        RegisterPortNetNames(
            decl, port, rp,
            {interconnect_names_, net_names_, uwire_drivers_,
             declared_interconnects_, UnresolvedNettypeOf(port.data_type)});
      };
  PortElabContext ctx{typedefs_,
                      kParamScope,
                      non_ansi_complete_ports_,
                      non_ansi_partial_ports_,
                      non_ansi_signed_ports_,
                      diag_,
                      arena_,
                      mod,
                      kShapes,
                      kNetTypes,
                      nettype_names_,
                      nettype_resolve_funcs_,
                      kDeclareVariableSize,
                      kRegisterNet};

  const TypeRefResolver kResolve =
      [&](DataType& dt, SourceLoc loc,
          std::span<const ProceduralLocal> arrays) {
        std::vector<Expr*> dims;
        InLocals(arrays, [&] {
          dims = TypeRefUnpackedDims(dt.type_ref_expr, mod);
          ResolveTypeRef(dt, loc, mod);
        });
        return dims;
      };
  ResolvePortTypeRefs(decl->port_expr_objects, kResolve, arena_);
  DeclarePortExprObjects(decl, mod, ctx);
  RecordPortExprDecls(decl, mod);
  ReportPortTypeParamErrors(*decl,
                            {mod->params, typedefs_, class_names_, unit_},
                            {typedefs_, unit_, class_names_}, diag_);
  ResolvePortTypeRefs(decl->ports, kResolve, arena_);
  for (const auto& port : decl->ports) {
    if (RejectIllegalPortType(port, diag_)) continue;

    RtlirPort rp = ElaborateOnePort(decl, port, ctx);
    if (port.port_expr != nullptr && rp.direction == Direction::kNone) {
      rp.direction = PortExprDirection(decl, port.port_expr);
    }
    kRegisterNet(port, rp);
    rp.loc = port.loc;
    {
      ParamRangeRegistryGuard registry(mod);
      FoldPortDefaultValue(arena_, kParamScope, rp);
    }
    rp.elem_type_is_unpacked_array =
        port.data_type.kind == DataTypeKind::kNamed &&
        !port.unpacked_dims.empty() &&
        td_array_dims_.contains(port.data_type.type_name);
    rp.type_is_array =
        PortTypeIsArray(port.data_type, typedefs_, td_array_dims_);

    if (port.is_interface_port || InterfaceOfPort(port) != nullptr) {
      rp.is_interface_port = true;
      rp.interface_type_name = port.data_type.type_name;
    }

    ValidateFixedSizePortDims(decl, port, rp, ctx);
    LayOutPortObject(decl, port, rp, ctx);
    mod->ports.push_back(rp);
  }
}

}  // namespace delta
