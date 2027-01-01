#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/constant_xz_bits.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_data.h"
#include "elaborator/elaborator_defparam_block.h"
#include "elaborator/elaborator_defparam_walk.h"
#include "elaborator/elaborator_gen_block_interfaces.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/net_data_type.h"
#include "elaborator/param_value_assignability.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static bool CollectPathSteps(const Expr* expr, const ScopeMap& scope,
                             HierPath& out) {
  if (expr->kind == ExprKind::kMemberAccess) {
    if (!CollectPathSteps(expr->lhs, scope, out)) return false;
    out.push_back({expr->rhs->text, false, 0, {}, {}});
    return true;
  }
  if (expr->kind == ExprKind::kSelect) {
    if (!CollectPathSteps(expr->base, scope, out)) return false;
    auto index = ConstEvalInt(expr->index, scope);
    if (!index) return false;
    out.back().has_index = true;
    out.back().index = *index;
    return true;
  }
  if (expr->kind == ExprKind::kIdentifier) {
    out.push_back({expr->text, false, 0, {}, {}});
    return true;
  }
  return false;
}

using ParamNames = std::unordered_set<std::string_view>;

static bool RhsContainsHierarchicalRef(const Expr* e, const ParamNames& params);

static bool AnyScalarChildContainsHierarchicalRef(const Expr* e,
                                                  const ParamNames& params) {
  return RhsContainsHierarchicalRef(e->lhs, params) ||
         RhsContainsHierarchicalRef(e->rhs, params) ||
         RhsContainsHierarchicalRef(e->base, params) ||
         RhsContainsHierarchicalRef(e->index, params) ||
         RhsContainsHierarchicalRef(e->index_end, params) ||
         RhsContainsHierarchicalRef(e->condition, params) ||
         RhsContainsHierarchicalRef(e->true_expr, params) ||
         RhsContainsHierarchicalRef(e->false_expr, params) ||
         RhsContainsHierarchicalRef(e->repeat_count, params);
}

static bool AnyListChildContainsHierarchicalRef(const Expr* e,
                                                const ParamNames& params) {
  for (const auto* a : e->args) {
    if (RhsContainsHierarchicalRef(a, params)) return true;
  }
  for (const auto* elem : e->elements) {
    if (RhsContainsHierarchicalRef(elem, params)) return true;
  }
  return false;
}

static bool NamesPartOfParam(const Expr* e, const ParamNames& params) {
  if (e->kind == ExprKind::kSelect) return NamesPartOfParam(e->base, params);
  if (e->kind == ExprKind::kMemberAccess)
    return !e->is_scope_resolution && NamesPartOfParam(e->lhs, params);
  return params.count(e->text) > 0;
}

static bool RhsContainsHierarchicalRef(const Expr* e,
                                       const ParamNames& params) {
  if (!e) return false;
  if (e->kind == ExprKind::kMemberAccess)
    return !NamesPartOfParam(e, params) ||
           RhsContainsHierarchicalRef(e->lhs, params);
  if (e->kind == ExprKind::kIdentifier && !e->scope_prefix.empty()) return true;
  if (AnyScalarChildContainsHierarchicalRef(e, params)) return true;
  return AnyListChildContainsHierarchicalRef(e, params);
}

static RtlirParamDecl* ModuleParamNamed(RtlirModule& mod,
                                        std::string_view name) {
  for (auto& p : mod.params) {
    if (p.name == name && p.gen_block_prefix.empty()) return &p;
  }
  return nullptr;
}

RtlirParamDecl* Elaborator::ResolveDefparamSteps(RtlirModule* root,
                                                 const HierPath& path,
                                                 const HierPath& writer,
                                                 RtlirModule** out_mod) {
  if (path.size() < 2) return nullptr;

  std::vector<PathDescent> descents;
  RtlirModule* cur =
      DescendDefparamPath(root, path, writer, descents,
                          [this](RtlirModule& parent, RtlirModuleInst& elem) {
                            IsolateArrayElement(parent, elem, arena_);
                          });
  if (!cur) return nullptr;

  RtlirParamDecl* param = ModuleParamNamed(*cur, path.back().name);
  if (param != nullptr && out_mod != nullptr) *out_mod = cur;
  return param;
}

RtlirParamDecl* Elaborator::ResolveDefparamFromTop(const HierPath& path,
                                                   DefparamTopRooted& rooted) {
  const RtlirModule* writer = rooted.root;
  RtlirModule* top = nullptr;
  for (auto* candidate : defparam_top_roots_) {
    if (candidate->name == path.front().name) top = candidate;
  }
  if (top == nullptr) return nullptr;
  rooted.root = top;
  rooted.steps.assign(path.begin() + 1, path.end());
  if (EscapesWriterBlock(defparam_writer_blocks_, writer, top, rooted.steps))
    return nullptr;
  if (rooted.steps.size() != 1) {
    return ResolveDefparamSteps(top, rooted.steps, {}, &rooted.target_mod);
  }
  rooted.target_mod = top;
  return ModuleParamNamed(*top, rooted.steps.front().name);
}

struct OwnTypes {
  TypedefMap typedefs;
  std::unordered_map<std::string_view, std::vector<Expr*>> dims;
};

static void NameType(std::string_view name, const DataType& type,
                     const std::vector<Expr*>& dims, OwnTypes& own) {
  own.typedefs.insert_or_assign(name, type);
  own.dims.erase(name);
  if (!dims.empty()) own.dims.emplace(name, dims);
}

static OwnTypes OwnTypesOf(const RtlirModule& mod, const TypeShapeTables& all) {
  OwnTypes own{.typedefs = all.typedefs, .dims = all.typedef_dims};
  for (const auto* item : mod.decl->items) {
    if (item->kind != ModuleItemKind::kTypedef ||
        item->typedef_type.kind == DataTypeKind::kImplicit)
      continue;
    NameType(item->name, item->typedef_type, item->unpacked_dims, own);
  }
  for (const RtlirParamDecl& param : mod.params) {
    if (param.bound_type == nullptr) continue;
    NameType(param.name, param.bound_type->element, param.bound_type->dims,
             own);
  }
  return own;
}

static bool DeclTypeRangeFollowsScope(const RtlirParamDecl& p,
                                      const TypedefMap& typedefs) {
  const DataType* dtype = p.decl_type;
  if (dtype->packed_dim_left != nullptr) return true;
  return dtype->kind == DataTypeKind::kNamed &&
         FindNamedType(*dtype, typedefs) != nullptr;
}

static void RefoldOverride(RtlirParamDecl& p, const Expr* expr,
                           const ScopeMap& scope) {
  auto val = FoldParamValue(p, expr, scope);
  p.resolved_value = ConvertOverrideValue(val.value_or(p.resolved_value), p);
  RecordResolvedHighWords(p, expr, scope);
}

static bool OverrideExprReproducesValue(const RtlirParamDecl& p) {
  if (p.override_expr == nullptr || p.override_module == nullptr) return false;
  ParamRangeRegistryGuard instantiating_module_guard(p.override_module);
  auto val = FoldParamValue(p, p.override_expr, p.override_scope);
  return val && ConvertOverrideValue(*val, p) == p.resolved_value;
}

static void ReconvertOverrideValue(RtlirParamDecl& p, bool refold_override) {
  if (p.defparam_value_expr != nullptr) {
    ParamRangeRegistryGuard defparam_module_guard(p.defparam_module);
    RegisteredGenScopeGuard gen_scope_guard(p.defparam_value_scopes);
    RefoldOverride(p, p.defparam_value_expr, p.defparam_value_scope);
    return;
  }
  if (refold_override) {
    ParamRangeRegistryGuard instantiating_module_guard(p.override_module);
    RefoldOverride(p, p.override_expr, p.override_scope);
    return;
  }
  p.resolved_value = ConvertOverrideValue(p.resolved_value, p);
}

static void ResizeParamToRecomputedRange(RtlirParamDecl& p,
                                         const TypedefMap& typedefs,
                                         const ScopeMap& scope) {
  if (!DeclTypeRangeFollowsScope(p, typedefs)) return;
  const bool kRefoldOverride = OverrideExprReproducesValue(p);
  const DataType& dtype = *p.decl_type;
  PopulateParamTypeInfo(p, dtype, typedefs, scope);
  RecordParamDeclRange(p, dtype, scope);
  if (p.from_override) ReconvertOverrideValue(p, kRefoldOverride);
}

static ScopeMap ScopeOverlaidWith(ScopeMap outer, const ScopeMap& own) {
  for (const auto& [kName, kValue] : own) outer[kName] = kValue;
  return outer;
}

static bool RefoldsFromInstantiation(const RtlirParamDecl& p,
                                     const RtlirModule* parent) {
  return !p.is_type_param && p.override_expr != nullptr &&
         p.override_module == parent && p.defparam_value_expr == nullptr;
}

void Elaborator::RefoldChildOverrides(RtlirModule* mod,
                                      const ScopeMap& mod_scope) {
  for (auto& child : mod->children) {
    RtlirModule* cm = child.resolved;
    if (cm == nullptr || cm == mod) continue;
    bool changed = false;
    for (auto& p : cm->params) {
      if (!RefoldsFromInstantiation(p, mod)) continue;
      int64_t before = p.resolved_value;
      ScopeMap scope = ScopeOverlaidWith(p.override_scope, mod_scope);
      if (p.config_locked) {
        scope = ScopeOverlaidWith(std::move(scope), config_localparam_scope_);
      }
      RefoldOverride(p, p.override_expr, scope);
      changed = changed || p.resolved_value != before;
    }
    if (changed) RecomputeDependentParams(cm);
  }
}

static std::vector<RtlirUnpackedDim> FixedUnpackedDims(
    const std::vector<Expr*>* declared, const ScopeMap& scope) {
  std::vector<RtlirUnpackedDim> dims;
  if (declared == nullptr) return dims;
  for (const Expr* dim : *declared) {
    auto folded = FoldUnpackedDimBounds(dim, scope);
    if (!folded) return {};
    dims.push_back(*folded);
  }
  return dims;
}

static std::vector<uint32_t> DimSizes(
    const std::vector<RtlirUnpackedDim>& dims) {
  std::vector<uint32_t> sizes;
  sizes.reserve(dims.size());
  for (const auto& dim : dims) sizes.push_back(dim.Size());
  return sizes;
}

static void ResizeUnpackedVariable(RtlirVariable& var, const ScopeMap& scope) {
  const std::vector<RtlirUnpackedDim> kDims =
      FixedUnpackedDims(var.declared_unpacked_dims, scope);
  if (kDims.empty()) return;
  var.unpacked_dims = kDims;
  var.unpacked_dim_sizes = DimSizes(kDims);
  var.unpacked_size = kDims[0].Size();
  var.unpacked_lo = kDims[0].Low();
  var.is_descending = kDims[0].left > kDims[0].right;
}

static void ResizeUnpackedNet(RtlirNet& net, const ScopeMap& scope) {
  const std::vector<RtlirUnpackedDim> kDims =
      FixedUnpackedDims(net.declared_unpacked_dims, scope);
  if (kDims.empty()) return;
  net.unpacked_dims = kDims;
  net.unpacked_dim_sizes = DimSizes(kDims);
}

static std::vector<Expr*> WrittenDims(const RtlirNet& net) {
  if (net.declared_unpacked_dims == nullptr) return {};
  return *net.declared_unpacked_dims;
}

static void ResizeParamSizedDecls(RtlirModule* mod, const ParamSizes& sizes) {
  const TypedefMap& typedefs = sizes.shapes.typedefs;
  for (auto& var : mod->variables) {
    ResizeUnpackedVariable(var, sizes.scope);
    if (var.dtype == nullptr) continue;
    var.width = EvalTypeWidth(*var.dtype, typedefs, sizes.scope);
  }
  for (auto& net : mod->nets) {
    ResizeUnpackedNet(net, sizes.scope);
    if (net.written_type == nullptr) continue;
    net.bits_by_selects = BitsBySelects(*net.written_type, WrittenDims(net),
                                        sizes.shapes, sizes.scope);
    if (net.dtype != nullptr)
      net.width = EvalTypeWidth(*net.dtype, typedefs, sizes.scope);
  }
}

void Elaborator::RecomputeDependentParams(RtlirModule* mod) {
  if (!mod) return;
  ParamRangeRegistryGuard param_range_guard(mod);
  const OwnTypes kOwn =
      OwnTypesOf(*mod, {typedefs_, td_array_dims_, class_names_});
  const TypedefMap& typedefs = kOwn.typedefs;
  TypedefRegistryGuard typedef_guard(&typedefs, &aggregate_typedef_names_,
                                     &type_ref_compare_, &kOwn.dims);
  for (auto& p : mod->params) {
    if (p.is_type_param) continue;
    if (p.is_unbounded) continue;
    auto scope = BuildParamScope(mod, {});
    ResizeParamToRecomputedRange(p, typedefs, scope);
    if (p.from_override) continue;
    if (!p.default_value) continue;
    auto val = FoldParamValue(p, p.default_value, scope);
    if (val) {
      p.resolved_value = *val;
      p.is_resolved = true;
      RecordResolvedHighWords(p, p.default_value, scope);
    }
  }
  const ScopeMap kScope = BuildParamScope(mod, {});
  const TypeShapeTables kShapes{typedefs, kOwn.dims, class_names_};
  const ParamSizes kSizes{kShapes, kScope};
  ResizeParamSizedDecls(mod, kSizes);
  ResizeParamSizedPorts(*mod->decl, *mod, kSizes, arena_);
  RetypeExpressionPorts(*mod, kShapes);
  defparam_resized_modules_.insert(mod);
  RefoldElabMessages(mod);
  RefoldChildOverrides(mod, BuildParamScope(mod, {}));
}

static bool VisibleAtDefparam(const RtlirParamDecl& p) {
  return ParamVisibleFromScopes(p.gen_block_prefix, RegisteredGenPrefixes());
}

struct DefparamOverride {
  const RtlirParamDecl* param;
  const Expr* val_expr;
  const ScopeMap& scope;
  SourceLoc loc;
  const RtlirModule* writer;
  bool whole;
  const GenBlockPrefixes& scopes;
};

static bool DefparamOverrideAllowed(DiagEngine& diag,
                                    const DefparamOverride& ovr) {
  if (ovr.param->is_type_param) {
    diag.Error(ovr.loc, "defparam cannot override a type parameter",
               Subclause("23.10.1"));
    return false;
  }
  if (ovr.param->is_localparam) {
    diag.Error(ovr.loc, "defparam cannot override a local parameter",
               Subclause("23.10.1"));
    return false;
  }
  if (ovr.param->config_locked) {
    return false;
  }
  ParamNames writer_params;
  for (const auto& p : ovr.writer->params) {
    if (VisibleAtDefparam(p)) writer_params.insert(p.name);
  }
  if (RhsContainsHierarchicalRef(ovr.val_expr, writer_params)) {
    diag.Error(ovr.loc,
               "defparam right-hand side may only reference parameters "
               "declared in the same module",
               Subclause("23.10.1"));
    return false;
  }
  return true;
}

using DefparamAppliedKey =
    std::tuple<RtlirModule*, const ModuleItem*, size_t, std::string_view>;
struct DefparamAppliedRecord {
  std::set<DefparamAppliedKey>& applied;
  const DefparamAppliedKey& key;
};

static void ReportNonConstantDefparam(DiagEngine& diag, SourceLoc loc) {
  diag.Error(loc,
             "defparam right-hand side must be a constant expression built "
             "from numbers and parameters",
             Subclause("23.10.1"));
}

ScopeMap DefparamWriterNames(const ScopeMap& scope, const RtlirModule& writer) {
  ScopeMap names = scope;
  for (const auto& p : writer.params) {
    if (VisibleAtDefparam(p)) names.try_emplace(p.name, 0);
  }
  return names;
}

static ScopeMap WriterNames(const DefparamOverride& ovr) {
  return DefparamWriterNames(ovr.scope, *ovr.writer);
}

static std::optional<int64_t> EvalDefparamOverride(
    DiagEngine& diag, const DefparamOverride& ovr,
    const DefparamAppliedRecord& rec) {
  if (auto real = RealOverrideValue(ovr.val_expr, ovr.scope)) {
    return ConvertOverrideValue(RoundRealToInteger(*real), *ovr.param);
  }
  auto val = FoldParamValue(*ovr.param, ovr.val_expr, ovr.scope);
  if (!val) {
    if (!IsConstantExpr(ovr.val_expr, WriterNames(ovr))) {
      ReportNonConstantDefparam(diag, ovr.loc);
    } else {
      diag.Warning(ovr.loc, "defparam value is not constant",
                   Subclause("23.10.1"));
    }
    rec.applied.insert(rec.key);
    return std::nullopt;
  }
  return ConvertOverrideValue(*val, *ovr.param);
}

static void ReplaceStringParamValue(RtlirParamDecl& pd, const Expr* val_expr,
                                    Arena& arena) {
  if (!pd.is_string_value) return;
  if (!RecordStringParamChars(pd, val_expr, arena)) pd.is_string_value = false;
}

auto Elaborator::CollectDefparamSites(RtlirModule* mod,
                                      const ModuleDecl* decl) const
    -> std::vector<DefparamSite> {
  std::vector<DefparamSite> sites;
  for (const auto* item : decl->items) {
    if (item->kind != ModuleItemKind::kDefparam) continue;
    sites.push_back({item, {}, {}, {}, {}});
  }
  auto it = generate_defparams_.find(mod);
  if (it != generate_defparams_.end())
    sites.insert(sites.end(), it->second.begin(), it->second.end());
  return sites;
}

static const Expr* DefparamOverrideExpr(const Expr* val_expr) {
  return val_expr->kind == ExprKind::kIntegerLiteral ? val_expr : nullptr;
}

static bool IsConstantWholeValue(const Expr* value, const ScopeMap& names) {
  const Expr* pattern = UntypedPattern(value);
  if (pattern->kind != ExprKind::kAssignmentPattern)
    return IsConstantExpr(value, names);
  for (const Expr* item : pattern->elements) {
    if (!ConstEvalInt(item, names) && !IsConstantWholeValue(item, names))
      return false;
  }
  return true;
}

static bool WholeValueIsConstant(DiagEngine& diag,
                                 const DefparamOverride& ovr) {
  if (IsConstantWholeValue(ovr.val_expr, WriterNames(ovr))) return true;
  ReportNonConstantDefparam(diag, ovr.loc);
  return false;
}

static bool SetWholeAggregateDefparamValue(DiagEngine& diag,
                                           RtlirParamDecl& param,
                                           const DefparamOverride& ovr,
                                           const DefparamAppliedRecord& rec) {
  if (!WholeValueIsConstant(diag, ovr)) {
    rec.applied.insert(rec.key);
    return false;
  }
  param.override_expr = ovr.val_expr;
  return true;
}

static bool SetDefparamValue(DiagEngine& diag, RtlirParamDecl& param,
                             const DefparamOverride& ovr,
                             const DefparamAppliedRecord& rec) {
  if (ovr.whole) {
    if (!SetWholeAggregateDefparamValue(diag, param, ovr, rec)) return false;
  } else {
    auto value = EvalDefparamOverride(diag, ovr, rec);
    if (!value) return false;
    param.resolved_value = *value;
    ApplyOverrideRealness(param, RealOverrideValue(ovr.val_expr, ovr.scope));
    param.override_expr = DefparamOverrideExpr(ovr.val_expr);
  }
  param.is_resolved = true;
  param.from_override = true;
  return true;
}

static bool ApplyDefparamValue(DiagEngine& diag, RtlirParamDecl& param,
                               const ParamValueScope& target,
                               const DefparamOverride& ovr,
                               const DefparamAppliedRecord& rec) {
  if (!DefparamOverrideAllowed(diag, ovr)) {
    rec.applied.insert(rec.key);
    return false;
  }
  ReportOverrideNotAssignable(
      param, target, {ovr.val_expr, ovr.writer, ovr.scope, ovr.scopes}, diag);
  return SetDefparamValue(diag, param, ovr, rec);
}

void Elaborator::ApplyDefparamSite(RtlirModule* mod, const DefparamSite& site,
                                   const ScopeMap& scope) {
  for (size_t idx = 0; idx < site.item->defparam_assigns.size(); ++idx) {
    auto key = std::make_tuple(mod, site.item, idx, site.prefix);
    if (applied_defparams_.count(key)) continue;
    const auto& [kPathExpr, kValExpr] = site.item->defparam_assigns[idx];
    HierPath path;
    if (!CollectPathSteps(kPathExpr, scope, path)) continue;
    DefparamTopRooted rooted{mod, path, mod};
    auto* param =
        ResolveDefparamSteps(mod, path, site.path, &rooted.target_mod);
    if (param == nullptr && site.path.empty()) {
      param = ResolveDefparamFromTop(path, rooted);
    }
    if (!param) {
      BlockParamDefparam block{kValExpr, scope, site.item->loc, diag_, arena_};
      if (ApplyBlockParamDefparam(mod, site.path, path, block)) {
        applied_defparams_.insert(key);
      }
      continue;
    }
    RtlirModule* target_mod = rooted.target_mod;
    const OwnTypes kTarget =
        OwnTypesOf(*target_mod, {typedefs_, td_array_dims_, class_names_});
    const TypedefMap& target_types = kTarget.typedefs;
    DefparamOverride ovr{
        param,       kValExpr,
        scope,       site.item->loc,
        mod,         TakesValueWhole(*param, kValExpr, target_types),
        site.scopes,
    };
    DefparamAppliedRecord rec{applied_defparams_, key};
    const TypeShapeTables kTargetTables{target_types, kTarget.dims,
                                        class_names_};
    if (!ApplyDefparamValue(diag_, *param,
                            {kTargetTables, BuildParamScope(target_mod), unit_},
                            ovr, rec))
      continue;
    RecordResolvedHighWords(*param, kValExpr, scope);
    param->defparam_value_expr = kValExpr;
    param->defparam_value_scope = scope;
    param->defparam_value_scopes = site.scopes;
    param->defparam_value_consts = site.consts;
    param->defparam_module = mod;
    mod->defparams.push_back(
        {target_mod,
         std::string(param->gen_block_prefix) + std::string(param->name),
         kValExpr});
    ReplaceStringParamValue(*param, kValExpr, arena_);
    param->value_has_xz = WrittenValueHoldsXZ(
        *param, param->decl_type,
        {.value = kValExpr, .names_in = mod, .visible = site.scopes},
        typedefs_);
    RecomputeDependentParams(target_mod);
    applied_defparams_.insert(key);
  }
}

void Elaborator::ApplyDefparams(RtlirModule* mod, const ModuleDecl* decl) {
  ParamRangeRegistryGuard param_range_guard(mod);
  for (const auto& site : CollectDefparamSites(mod, decl)) {
    RegisteredGenScopeGuard gen_scope_guard(site.scopes);
    ScopeMap scope = BuildParamScope(mod, site.scopes);
    for (const auto& [kName, kValue] : site.consts) scope[kName] = kValue;
    ApplyDefparamSite(mod, site, scope);
  }
}

static void CollectLocalGenerateBlockNames(
    const ModuleItem* item, std::unordered_set<std::string_view>& out) {
  switch (item->kind) {
    case ModuleItemKind::kGenerateIf:
      if (!item->name.empty()) out.insert(item->name);
      if (item->gen_else) CollectLocalGenerateBlockNames(item->gen_else, out);
      break;
    case ModuleItemKind::kGenerateCase:
      for (const auto& ci : item->gen_case_items)
        if (!ci.label.empty()) out.insert(ci.label);
      break;
    case ModuleItemKind::kGenerateFor:
      if (!item->name.empty()) out.insert(item->name);
      break;
    default:
      break;
  }
}

static void CheckDefparamItemEarlyAmbiguity(
    DiagEngine& diag, const ModuleItem* item,
    const std::unordered_set<std::string_view>& block_names,
    const std::unordered_set<std::string_view>& top_names) {
  for (const auto& assign : item->defparam_assigns) {
    HierPath parts;
    if (!CollectPathSteps(assign.first, {}, parts)) continue;
    if (parts.size() < 2) continue;
    auto lead = parts.front().name;
    if (block_names.count(lead) && top_names.count(lead)) {
      diag.Error(item->loc,
                 "defparam hierarchical name would resolve differently once "
                 "the like-named generate block is elaborated",
                 Subclause("23.10.4.2"));
    }
  }
}

void Elaborator::CheckEarlyResolutionAmbiguity(
    RtlirModule* mod, const std::unordered_set<std::string_view>& top_names) {
  const auto* decl = FindModule(mod->name);
  if (!decl) return;

  std::unordered_set<std::string_view> block_names;
  for (const auto* item : decl->items)
    CollectLocalGenerateBlockNames(item, block_names);
  if (block_names.empty()) return;

  for (const auto* item : decl->items) {
    if (item->kind != ModuleItemKind::kDefparam) continue;
    CheckDefparamItemEarlyAmbiguity(diag_, item, block_names, top_names);
  }
}

static bool RefersToArrayedInterface(const RtlirModule* parent,
                                     const RtlirModuleInst& child) {
  for (const RtlirPortBinding& binding : child.port_bindings) {
    const std::string_view kName = ConnectedInterfaceName(binding.connection);
    for (const RtlirModuleInst& sibling : parent->children) {
      if (!sibling.array.path.empty() &&
          SelectsWithin(kName, sibling.array.path))
        return true;
    }
  }
  return false;
}

static void NoteInstanceBlock(DefparamWriterBlocks& blocks, RtlirModule* parent,
                              const RtlirModuleInst& child) {
  if (child.resolved == nullptr) return;
  if (RefersToArrayedInterface(parent, child)) {
    blocks[child.resolved] = {parent, {}, child.resolved, true};
    return;
  }
  if (!child.array.name.empty()) {
    blocks[child.resolved] = {parent, {}, child.resolved};
    return;
  }
  if (!child.gen_block_path.empty()) {
    blocks[child.resolved] = {parent, child.gen_block_path, nullptr};
    return;
  }
  auto it = blocks.find(parent);
  if (it == blocks.end()) return;
  const DefparamWriterBlock kOuter = it->second;
  blocks[child.resolved] = kOuter;
}

void Elaborator::ApplyDefparamsRecursively(RtlirModule* mod) {
  if (!mod) return;
  IsolateArrayElements(*mod, arena_, *unit_);
  if (auto* decl = FindModule(mod->name)) {
    ApplyDefparams(mod, decl);
  }
  for (auto& child : mod->children) {
    NoteInstanceBlock(defparam_writer_blocks_, mod, child);
    ApplyDefparamsRecursively(child.resolved);
  }
}

static bool StepsEndAtSpecparam(RtlirModule* root, const HierPath& steps) {
  std::vector<PathDescent> descents;
  const RtlirModule* owner = DescendDefparamPath(root, steps, {}, descents);
  return owner != nullptr &&
         DeclaredSpecparamNames(owner->decl).contains(steps.back().name);
}

static bool DefparamTargetsSpecparam(RtlirModule* mod, const HierPath& path,
                                     const std::vector<RtlirModule*>& tops) {
  if (path.empty()) return false;
  if (StepsEndAtSpecparam(mod, path)) return true;
  for (RtlirModule* top : tops) {
    if (path.size() < 2 || top->name != path.front().name) continue;
    if (StepsEndAtSpecparam(top, HierPath(path.begin() + 1, path.end())))
      return true;
  }
  return false;
}

static const RtlirParamDecl* ParamAtPath(RtlirModule* root,
                                         const HierPath& path,
                                         const HierPath& writer = {}) {
  std::vector<PathDescent> descents;
  DefparamPathEnd reach = WalkDefparamPath(root, path, writer, descents);
  std::string block_prefix;
  for (const HierStep& block : reach.blocks) {
    block_prefix += std::format("{}_", block.name);
    if (block.has_index) block_prefix += std::format("{}_", block.index);
  }
  for (const auto& p : reach.mod->params) {
    if (p.gen_block_prefix == block_prefix && p.name == path.back().name)
      return &p;
  }
  return nullptr;
}

const RtlirParamDecl* Elaborator::ParamAtPathFromAnyRoot(RtlirModule* mod,
                                                         const HierPath& path) {
  if (const RtlirParamDecl* p = ParamAtPath(mod, path)) return p;
  for (RtlirModule* top : defparam_top_roots_) {
    if (path.size() < 2 || top->name != path.front().name) continue;
    if (const RtlirParamDecl* p =
            ParamAtPath(top, HierPath(path.begin() + 1, path.end())))
      return p;
  }
  return nullptr;
}

const RtlirParamDecl* Elaborator::ParamOfWhichPathNamesAPart(
    RtlirModule* mod, const HierPath& path) {
  for (size_t len = 1; len < path.size(); ++len) {
    HierPath whole(path.begin(),
                   path.begin() + static_cast<std::ptrdiff_t>(len));
    if (const RtlirParamDecl* p = ParamAtPathFromAnyRoot(mod, whole)) return p;
  }
  return nullptr;
}

bool Elaborator::ReportUnappliedDefparamPath(RtlirModule* mod, SourceLoc loc,
                                             const HierPath& path,
                                             const HierPath& writer) {
  DefparamTopRooted any{nullptr, path, mod};
  if (ResolveDefparamSteps(mod, path, {}) != nullptr ||
      ResolveDefparamFromTop(path, any) != nullptr) {
    auto block = defparam_writer_blocks_.find(mod);
    if (block != defparam_writer_blocks_.end() &&
        block->second.arrayed_interface) {
      diag_.Error(loc,
                  "defparam inside an instance whose port actuals refer to "
                  "an arrayed interface reaches a parameter outside that "
                  "instance",
                  Subclause("25.3"));
      return true;
    }
    diag_.Error(loc,
                "defparam inside a generate block or an array of instances "
                "reaches a parameter outside that hierarchy",
                Subclause("23.10.1"));
    return true;
  }
  if (ParamAtPath(mod, path, writer) != nullptr ||
      ParamAtPathFromAnyRoot(mod, path) != nullptr) {
    diag_.Error(loc, "defparam cannot override a local parameter",
                Subclause("23.10.1"));
    return true;
  }
  if (const RtlirParamDecl* whole = ParamOfWhichPathNamesAPart(mod, path)) {
    diag_.Error(loc,
                std::format("defparam names a part of parameter '{}', which "
                            "is overridden only as a whole",
                            whole->name),
                Subclause("6.20.2"));
    return true;
  }
  if (!DefparamTargetsSpecparam(mod, path, defparam_top_roots_)) return false;
  diag_.Error(
      loc,
      std::format("defparam cannot override specparam '{}'", path.back().name),
      Subclause("6.20.5"));
  return true;
}

void Elaborator::ReportUnresolvedDefparamSite(RtlirModule* mod,
                                              const DefparamSite& site,
                                              const ScopeMap& mod_scope) {
  ScopeMap scope = mod_scope;
  for (const auto& [kName, kValue] : site.consts) scope[kName] = kValue;
  for (size_t idx = 0; idx < site.item->defparam_assigns.size(); ++idx) {
    auto key = std::make_tuple(mod, site.item, idx, site.prefix);
    if (applied_defparams_.count(key)) continue;
    const Expr* path_expr = site.item->defparam_assigns[idx].first;
    HierPath path;
    if (CollectPathSteps(path_expr, scope, path) &&
        ReportUnappliedDefparamPath(mod, site.item->loc, path, site.path)) {
      continue;
    }
    diag_.Warning(site.item->loc, "defparam target not found",
                  Subclause("23.10.1"));
  }
}

void Elaborator::ReportUnresolvedDefparams(RtlirModule* mod,
                                           const ModuleDecl* decl) {
  ParamRangeRegistryGuard param_range_guard(mod);
  for (const auto& site : CollectDefparamSites(mod, decl)) {
    RegisteredGenScopeGuard gen_scope_guard(site.scopes);
    ReportUnresolvedDefparamSite(mod, site, BuildParamScope(mod, site.scopes));
  }
}

void Elaborator::WarnUnresolvedDefparams(RtlirModule* mod) {
  if (!mod) return;
  if (auto* decl = FindModule(mod->name)) {
    ReportUnresolvedDefparams(mod, decl);
  }
  for (auto& child : mod->children) {
    WarnUnresolvedDefparams(child.resolved);
  }
}

}  // namespace delta
