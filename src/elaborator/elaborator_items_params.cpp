#include "elaborator/elaborator_items_params.h"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/constant_xz_bits.h"
#include "elaborator/declaration_patterns.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_type_facts.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/net_data_type.h"
#include "elaborator/param_value_assignability.h"
#include "elaborator/rtlir.h"
#include "elaborator/simple_bit_vector.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_param_restriction.h"
#include "elaborator/type_param_scope_prefix.h"
#include "elaborator/type_parameter_values.h"
#include "elaborator/unpacked_array_type.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

static bool IsRealIdentifier(const Expr* e) {
  if (e->scope_prefix.empty()) {
    if (ConstFuncRealLocal(e->text)) return true;
    if (DeclaresLocalName(e->text)) return false;
    if (const RtlirParamDecl* pd = RegisteredParamNamed(e->text))
      return pd->is_real_value &&
             RegisteredDeclarationNamed(e->text).param == pd;
  }
  return IsRealAggregatePart(e);
}

static bool IsRealOperand(const Expr* e) {
  if (e->kind == ExprKind::kRealLiteral || e->kind == ExprKind::kTimeLiteral)
    return true;
  if (e->kind == ExprKind::kIdentifier) return IsRealIdentifier(e);
  if (e->kind == ExprKind::kCall) {
    const ModuleItem* fn = RegisteredConstFunc(e);
    if (fn != nullptr) return IsConstFuncRealType(fn->return_type);
  }
  if (e->kind == ExprKind::kSelect || e->kind == ExprKind::kMemberAccess)
    return IsRealAggregatePart(e);
  if (e->kind != ExprKind::kSystemCall && e->kind != ExprKind::kCall)
    return false;
  return e->callee == "$itor" || e->callee == "$bitstoreal" ||
         e->callee == "$bitstoshortreal";
}

bool HasRealOperand(const Expr* e) {
  if (e == nullptr) return false;
  if (IsRealOperand(e)) return true;
  const Expr* const kChildren[] = {e->lhs, e->rhs, e->condition, e->true_expr,
                                   e->false_expr};
  for (const Expr* c : kChildren) {
    if (HasRealOperand(c)) return true;
  }
  for (const Expr* a : e->args) {
    if (HasRealOperand(a)) return true;
  }
  return false;
}

bool IsRealConstant(const Expr* e) {
  switch (e->kind) {
    case ExprKind::kUnary:
      return PropagatesReal(e->op) && IsRealConstant(e->lhs);
    case ExprKind::kBinary:
      return PropagatesReal(e->op) &&
             (IsRealConstant(e->lhs) || IsRealConstant(e->rhs));
    case ExprKind::kTernary:
      return IsRealConstant(e->true_expr) || IsRealConstant(e->false_expr);
    default:
      return IsRealOperand(e);
  }
}

static bool IsShortrealIdentifier(const Expr* e) {
  const RtlirParamDecl* pd =
      e->scope_prefix.empty() ? RegisteredParamNamed(e->text) : nullptr;
  return pd != nullptr && (pd->decl_is_shortreal || pd->value_is_shortreal);
}

static bool IsShortrealOperation(const Expr* e) {
  switch (e->op) {
    case TokenKind::kPlus:
    case TokenKind::kMinus:
    case TokenKind::kStar:
    case TokenKind::kSlash:
    case TokenKind::kPower:
      return IsShortrealValue(e->lhs) &&
             (e->kind == ExprKind::kUnary || IsShortrealValue(e->rhs));
    default:
      return false;
  }
}

bool IsShortrealValue(const Expr* e) {
  if (e == nullptr) return false;
  switch (e->kind) {
    case ExprKind::kCast:
      return e->text == "shortreal";
    case ExprKind::kSystemCall:
      return e->callee == "$bitstoshortreal";
    case ExprKind::kIdentifier:
      return IsShortrealIdentifier(e);
    case ExprKind::kUnary:
    case ExprKind::kBinary:
      return IsShortrealOperation(e);
    case ExprKind::kTernary:
      return IsShortrealValue(e->true_expr) && IsShortrealValue(e->false_expr);
    default:
      return false;
  }
}

bool TakesItsRangeFromItsValue(const DataType& type) {
  return type.kind == DataTypeKind::kImplicit &&
         type.packed_dim_left == nullptr;
}

bool TakesItsTypeFromItsValue(const DataType& type) {
  return TakesItsRangeFromItsValue(type) && !type.is_signed;
}

bool HoldsRealValue(const DataType& type, const Expr* value) {
  if (TakesItsTypeFromItsValue(type)) return HasRealOperand(value);
  return IsRealType(type.kind);
}

std::optional<int64_t> FoldRealValueAsInteger(const Expr* expr,
                                              const ScopeMap& scope) {
  if (!HasRealOperand(expr)) return std::nullopt;
  auto rval = ConstEvalReal(expr, scope);
  if (!rval || !std::isfinite(*rval)) return std::nullopt;
  return std::llround(*rval);
}

std::optional<int64_t> FoldParamValueRoundingReal(const Expr* value,
                                                  const DataType& type,
                                                  const ScopeMap& scope) {
  if (auto rounded = FoldRealValueAsInteger(value, scope)) return rounded;
  return FoldDeclaredParamValue(value, type, scope);
}

void ResolveConstantValue(RtlirParamDecl& pd, const Expr* init,
                          const DataType& type, const ScopeMap& scope) {
  if (TryFoldRealParamValue(pd, init, type, scope)) return;
  std::optional<int64_t> val;
  if (ParamExpectsIntegerValue(pd, type)) {
    val = FoldRealValueAsInteger(init, scope);
  }
  if (!val) val = FoldParamValue(pd, init, scope);
  if (!val) return;
  pd.resolved_value = *val;
  pd.is_resolved = true;
  RecordResolvedHighWords(pd, init, scope);
}

namespace {

void CheckTypeParamNotSetToValue(const ModuleItem* item, DiagEngine& diag) {
  if (item->data_type.kind == DataTypeKind::kVoid &&
      item->typedef_type.kind == DataTypeKind::kImplicit) {
    ReportTypeParamSetToNoType(item->name, item->loc, diag);
  }
}

void PopulateValueParamInfo(
    RtlirParamDecl& pd, std::unordered_set<std::string_view>& real_param_names,
    const TypedefMap& typedefs, const ScopeMap& scope) {
  PopulateParamTypeInfo(pd, *pd.decl_type, typedefs, scope);
  if (HoldsOneReal(pd)) real_param_names.insert(pd.name);
}

void ResolveParamConstValue(RtlirParamDecl& pd, const ModuleItem* item,
                            bool is_type, const ScopeMap& scope, Arena& arena) {
  if (is_type) return;
  ResolveConstantValue(pd, item->init_expr, *pd.decl_type, scope);
  if (pd.is_real_value) return;
  RecordStringParamValue(pd, item->init_expr, pd.decl_type, arena);
}

struct AssignedTypeParam {
  AssignedType type;
  SourceLoc loc;
};

std::optional<AssignedTypeParam> AssignedTypeParamType(
    const ModuleItem* item, RtlirParamDecl& pd, const RtlirModule* mod,
    const AssignedType& default_type, DiagEngine& diag) {
  const InstanceParamAssignments* assigns =
      pd.is_localparam || !pd.gen_block_prefix.empty() ? nullptr
                                                       : BodyParamAssignments();
  const Elaborator::ParamOverride* ovr =
      assigns == nullptr ? nullptr
                         : FindParamOverride(assigns->params, item->name);
  if (ovr == nullptr || ovr->value_expr == nullptr) {
    return AssignedTypeParam{default_type, item->loc};
  }
  const SourceLoc kLoc = ovr->value_expr->range.start;
  if (ovr->assigned_type->written.kind == DataTypeKind::kImplicit) {
    ReportTypeParamAssignedNoType({item->name, mod->name}, kLoc, diag);
    return std::nullopt;
  }
  pd.from_override = true;
  return AssignedTypeParam{*ovr->assigned_type, kLoc};
}

void ReportAssignedTypeOutsideRestriction(
    const ModuleItem* item, const AssignedTypeParam& assigned,
    const TypeParamRestrictionScope& scope, DiagEngine& diag) {
  const RestrictedTypeParam kParam{item->name, item->forward_type_kind};
  ReportTypeOutsideRestriction(kParam, item->typedef_type, item->loc, scope,
                               diag);
  ReportTypeOutsideRestriction(kParam, assigned.type.resolved.element,
                               assigned.loc, scope, diag);
}

void ApplyBodyParamAssignment(RtlirParamDecl& pd, const ModuleItem* item,
                              Arena& arena, const ParamValueScope& target,
                              DiagEngine& diag) {
  if (pd.is_localparam || !pd.gen_block_prefix.empty()) return;
  const InstanceParamAssignments* assigns = BodyParamAssignments();
  if (assigns == nullptr) return;
  ApplyParamOverride(pd, *assigns, item->name, target.tables.typedefs, arena);
  CheckDollarOverride(
      *assigns,
      {item->name, nullptr, &item->data_type, !item->unpacked_dims.empty()},
      target.tables, diag);
  ReportInstanceOverrideType(pd, *assigns, target, diag);
}

}  // namespace

static void RecordUntypedRealParam(
    const RtlirParamDecl& pd, const ModuleItem* item,
    std::unordered_set<std::string_view>& real_param_names) {
  if (pd.is_real_value && item->unpacked_dims.empty())
    real_param_names.insert(item->name);
}

bool HoldsOneReal(const RtlirParamDecl& pd) {
  return pd.decl_is_real && pd.unpacked_dims == nullptr;
}

const DataType* TakeTypedefArray(RtlirParamDecl& pd, const DataType* written,
                                 const TypeShapeTables& tables, Arena& arena) {
  if (written->operand_dims_taken) return written;
  std::vector<Expr*> own;
  if (pd.unpacked_dims != nullptr) own = *pd.unpacked_dims;
  const auto* whole =
      arena.Create<UnpackedArrayType>(WithTypedefDims(*written, own, tables));
  if (whole->dims.size() == own.size()) return written;
  pd.unpacked_dims = &whole->dims;
  return &whole->element;
}

void FoldParamUnpackedBounds(RtlirParamDecl& pd, const ScopeMap& scope) {
  if (pd.unpacked_dims == nullptr) return;
  std::vector<RtlirUnpackedDim> bounds;
  for (const Expr* dim : *pd.unpacked_dims) {
    auto folded = FoldUnpackedDimBounds(dim, scope);
    if (!folded) return;
    bounds.push_back(*folded);
  }
  pd.unpacked_bounds = std::move(bounds);
}

static const DataType& TypeKnownAhead(const ModuleItem& param,
                                      const TypedefMap& typedefs) {
  static const DataType kNoType;
  const DataType& type = param.data_type;
  const bool kUnknown =
      type.type_ref_expr != nullptr ||
      ResolvedTypeKind(type, typedefs) == DataTypeKind::kNamed;
  return kUnknown ? kNoType : type;
}

static RtlirParamDecl ValueParamAhead(const ModuleItem& item,
                                      const TypeShapeTables& tables,
                                      const ScopeMap& scope, Arena& arena) {
  RtlirParamDecl pd;
  pd.name = item.name;
  pd.loc = item.loc;
  pd.default_value = item.init_expr;
  if (!item.unpacked_dims.empty()) pd.unpacked_dims = &item.unpacked_dims;
  const DataType& type = *TakeTypedefArray(
      pd, &TypeKnownAhead(item, tables.typedefs), tables, arena);
  pd.decl_type = &type;
  PopulateParamTypeInfo(pd, type, tables.typedefs, scope);
  RecordParamDeclRange(pd, type, scope);
  FoldParamUnpackedBounds(pd, scope);
  const InstanceParamAssignments* assigns =
      item.is_localparam ? nullptr : BodyParamAssignments();
  if (assigns == nullptr ||
      !ApplyParamOverride(pd, *assigns, item.name, tables.typedefs, arena)) {
    ResolveConstantValue(pd, item.init_expr, type, scope);
  }
  return pd;
}

BodyParamsAhead::BodyParamsAhead(const ModuleDecl& decl, RtlirModule& mod,
                                 const TypeShapeTables& tables, ScopeMap scope,
                                 Arena& arena)
    : mod_(mod), own_count_(mod.params.size()) {
  ParamRangeRegistryGuard registry(&mod);
  for (const ModuleItem* item : decl.items) {
    if (item->kind != ModuleItemKind::kParamDecl ||
        item->init_expr == nullptr ||
        item->data_type.kind == DataTypeKind::kVoid ||
        std::ranges::any_of(mod.params, [&](const RtlirParamDecl& known) {
          return known.name == item->name;
        })) {
      continue;
    }
    RtlirParamDecl pd = ValueParamAhead(*item, tables, scope, arena);
    if (pd.is_resolved) BindDeclaredConstant(scope, pd.name, pd.resolved_value);
    mod_.params.push_back(std::move(pd));
  }
}

BodyParamsAhead::~BodyParamsAhead() {
  mod_.params.erase(
      mod_.params.begin() + static_cast<std::ptrdiff_t>(own_count_),
      mod_.params.end());
}

void RecordTypeParamActual(RtlirParamDecl& pd,
                           const std::vector<RtlirParamDecl>& earlier,
                           const TypedefMap& typedefs, Arena& arena) {
  const DataType* dt = pd.decl_type;
  if (dt == nullptr || dt->kind != DataTypeKind::kNamed ||
      !dt->scope_name.empty())
    return;
  auto names_it = [&](const RtlirParamDecl& p) {
    return p.is_type_param && p.name == dt->type_name;
  };
  auto tp = std::find_if(earlier.rbegin(), earlier.rend(), names_it);
  if (tp == earlier.rend()) return;
  auto bound = typedefs.find(dt->type_name);
  pd.type_param_actual = bound != typedefs.end()
                             ? arena.Create<DataType>(bound->second)
                             : tp->resolved_type;
}

void Elaborator::ResolveBodyTypeParam(const ModuleItem* item,
                                      const AssignedType& default_type,
                                      RtlirParamDecl& pd, RtlirModule* mod) {
  ReportTypeParamPrefixNotAClass(item->typedef_type.scope_name, item->loc,
                                 {mod->params, typedefs_, class_names_, unit_},
                                 diag_);
  auto assigned = AssignedTypeParamType(item, pd, mod, default_type, diag_);
  if (!assigned) return;
  ReportAssignedTypeOutsideRestriction(item, *assigned,
                                       {typedefs_, unit_, class_names_}, diag_);
  RecordTypedef(typedefs_, item->name, assigned->type.resolved.element);
  BindTypeParamDims(item->name, assigned->type.resolved.dims);
  pd.resolved_type = arena_.Create<DataType>(assigned->type.written);
}

AssignedType Elaborator::BodyTypeParamDefault(ModuleItem* item,
                                              RtlirModule* mod) {
  if (item->data_type.kind != DataTypeKind::kVoid) return {};
  if (item->init_expr != nullptr &&
      item->init_expr->kind == ExprKind::kTypeRef) {
    AssignedType referenced = TypeAssignedIn(mod, item->init_expr, item->loc);
    item->typedef_type = referenced.written;
    item->typedef_type.written_type_ref = item->init_expr;
    return referenced;
  }
  return {item->typedef_type,
          WithTypedefDims(item->typedef_type, {},
                          {typedefs_, td_array_dims_, class_names_})};
}

void Elaborator::ElaborateTypeParamBody(ModuleItem* item,
                                        const AssignedType& default_type,
                                        RtlirParamDecl& pd, RtlirModule* mod) {
  ResolveBodyTypeParam(item, default_type, pd, mod);
  pd.bound_type = TypeBoundTo(pd);
  if (!pd.gen_block_prefix.empty()) {
    const ScopeMap kTypeScope = BuildParamScope(mod);
    RecordPlaceTypeFacts(place_type_facts_[mod], pd.name, pd.gen_block_prefix,
                         {.typedefs = typedefs_,
                          .aggregates = aggregate_typedef_names_,
                          .arena = arena_},
                         &kTypeScope);
  }
  DeclareTypeParamEnums(item->typedef_type, pd, pd.from_override, mod);
}

void Elaborator::ElaborateValueParamBody(ModuleItem* item, RtlirParamDecl& pd,
                                         RtlirModule* mod,
                                         const ScopeMap& scope) {
  PopulateValueParamInfo(pd, real_param_names_, typedefs_, scope);
  RecordTypeParamActual(pd, mod->params, typedefs_, arena_);
  RecordParamDeclRange(pd, *pd.decl_type, scope);
  const TypeShapeTables kTables{typedefs_, td_array_dims_, class_names_};
  ApplyBodyParamAssignment(pd, item, arena_, {kTables, scope, unit_}, diag_);
  ValidateArrayInitPattern(item, mod);
  CheckOverridePattern(pd, scope, {typedefs_, td_array_dims_},
                       {aggregate_typedef_names_, diag_});
}

void Elaborator::ElaborateParamDecl(ModuleItem* item, RtlirModule* mod) {
  std::vector<Expr*> taken_dims =
      TypeRefUnpackedDims(item->data_type.type_ref_expr, mod);
  ResolveTypeRef(item->data_type, item->loc, mod);
  TakeOperandDims(taken_dims, item->data_type, item->unpacked_dims);
  const AssignedType kDefaultType = BodyTypeParamDefault(item, mod);
  const bool kIsType = kDefaultType.written.kind != DataTypeKind::kImplicit;

  CheckTypeParamNotSetToValue(item, diag_);

  RtlirParamDecl pd;
  pd.name = item->name;
  pd.loc = item->loc;
  pd.gen_block_prefix = InternedGenPrefix();
  pd.scopes = gen_prefix_scopes_;
  pd.is_type_param = kIsType;

  pd.is_localparam = item->is_localparam || mod->has_param_port_list;
  pd.default_value = item->init_expr;
  if (!item->unpacked_dims.empty()) pd.unpacked_dims = &item->unpacked_dims;
  if (kIsType) {
    ElaborateTypeParamBody(item, kDefaultType, pd, mod);
  } else {
    EmitDeclarationEnumMembers(item, true, mod);
    pd.decl_type =
        TakeTypedefArray(pd, &item->data_type,
                         {typedefs_, td_array_dims_, class_names_}, arena_);
  }
  const ScopeMap kScope = BuildParamScope(mod);
  FoldParamUnpackedBounds(pd, kScope);
  if (!kIsType) ElaborateValueParamBody(item, pd, mod, kScope);

  const bool kFoldsDefault = item->init_expr != nullptr && !pd.from_override;
  if (kFoldsDefault && item->init_expr->kind == ExprKind::kIdentifier &&
      (item->init_expr->text == "$" ||
       RefersToUnboundedParam(mod, item->init_expr->text))) {
    pd.is_unbounded = true;
    ValidateUnboundedParamType(
        {item->name, &item->data_type, !item->unpacked_dims.empty(), item->loc},
        {typedefs_, td_array_dims_, class_names_}, diag_);
  } else if (kFoldsDefault) {
    if (ContainsDollarSubexpr(item->init_expr)) {
      diag_.Error(item->loc,
                  std::format("'$' may only be assigned to parameter '{}' as a "
                              "complete, self-contained expression",
                              item->name),
                  Subclause("6.20.7"));
    }
    ValidateTypenameAsElabConstant(item->init_expr);
    ResolveParamConstValue(pd, item, kIsType, kScope, arena_);
    RecordUntypedRealParam(pd, item, real_param_names_);
  }
  pd.value_has_xz = ParamValueHoldsXZ(
      pd, &item->data_type, *mod,
      {.own = gen_prefix_scopes_, .instantiating = RegisteredGenPrefixes()},
      typedefs_);
  final_param_values_.Give(current_inst_path_, pd);
  mod->params.push_back(pd);

  const_names_.insert(item->name);
}

std::unordered_map<std::string_view, const ClassDecl*> BuildParamClassRegistry(
    const CompilationUnit* unit, const ModuleDecl* decl) {
  std::unordered_map<std::string_view, const ClassDecl*> registry =
      ClassesByName(unit->classes);
  if (decl == nullptr) return registry;
  for (const ModuleItem* item : decl->items) {
    if (item->kind == ModuleItemKind::kClassDecl)
      registry.insert_or_assign(item->class_decl->name, item->class_decl);
  }
  return registry;
}

}  // namespace delta
