#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/dollar_contexts.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "elaborator/unit_param_values.h"
#include "elaborator/unit_scope_order.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

struct ClassParamRegistration {
  const ClassDecl* cls;
  std::unordered_set<std::string_view> formals;
  std::string_view key_prefix;
  std::string_view type_scope;
  ScopeMap values;
  ScopeMap& cu_param_scope;
  Arena& arena;
  DiagEngine& diag;
  const std::unordered_set<std::string_view>* specparams = nullptr;
  const RtlirModule* module = nullptr;
  const GenBlockPrefixes* scopes = nullptr;
  const TypedefMap* typedefs = nullptr;
  const ClassParamRegistration* outer = nullptr;
  const CompilationUnit* unit = nullptr;
};

static std::optional<size_t> TypeParamBefore(const ClassDecl& cls,
                                             std::string_view name,
                                             size_t limit) {
  if (!cls.type_param_names.contains(name)) return std::nullopt;
  const auto kEnd = cls.params.begin() + static_cast<std::ptrdiff_t>(limit);
  const auto kAt =
      std::find_if(cls.params.begin(), kEnd,
                   [name](const auto& param) { return param.first == name; });
  if (kAt == kEnd) return std::nullopt;
  return static_cast<size_t>(kAt - cls.params.begin());
}

static DataType InOuterScopes(const DataType& type,
                              const ClassParamRegistration& reg, size_t limit);

static DataType BoundToDefault(const DataType& type,
                               const ClassParamRegistration& at, size_t i) {
  const DataType& fallback = at.cls->param_types[i];
  if (fallback.kind == DataTypeKind::kImplicit &&
      fallback.type_ref_expr == nullptr)
    return type;
  return WithElementType(type, InOuterScopes(fallback, at, i));
}

static DataType InOuterScopes(const DataType& type,
                              const ClassParamRegistration& reg, size_t limit) {
  if (type.kind != DataTypeKind::kNamed ||
      (!type.scope_name.empty() && type.scope_name != reg.cls->name))
    return type;
  if (std::optional<size_t> own =
          TypeParamBefore(*reg.cls, type.type_name, limit))
    return BoundToDefault(type, reg, *own);
  for (const ClassParamRegistration* outer = reg.outer; outer != nullptr;
       outer = outer->outer) {
    if (std::optional<size_t> index = TypeParamBefore(
            *outer->cls, type.type_name, outer->cls->params.size()))
      return BoundToDefault(type, *outer, *index);
    DataType scoped = InClassScope(type, *outer->cls, outer->type_scope);
    if (!scoped.scope_name.empty()) return scoped;
  }
  return reg.unit != nullptr ? InUnitScope(type, *reg.unit) : type;
}

static DataType InOuterScopes(const DataType& type,
                              const ClassParamRegistration& reg) {
  return InOuterScopes(type, reg, reg.cls->params.size());
}

static std::optional<size_t> OwnTypedefBefore(const DataType& type,
                                              const ClassParamRegistration& reg,
                                              size_t limit) {
  if (type.kind != DataTypeKind::kNamed || type.scope_name != reg.type_scope)
    return std::nullopt;
  for (size_t k = 0; k < limit; ++k) {
    const ClassMember* m = reg.cls->members[k];
    if (m->kind == ClassMemberKind::kTypedef && m->name == type.type_name)
      return k;
  }
  return std::nullopt;
}

static DataType ThroughOwnTypedefs(const DataType& type,
                                   const ClassParamRegistration& reg,
                                   size_t limit) {
  std::optional<size_t> own = OwnTypedefBefore(type, reg, limit);
  if (!own) return InOuterScopes(type, reg);
  const DataType kAliased =
      InClassScope(reg.cls->members[*own]->typedef_item->typedef_type, *reg.cls,
                   reg.type_scope);
  if (kAliased.kind != DataTypeKind::kNamed) return type;
  return WithElementType(type, ThroughOwnTypedefs(kAliased, reg, *own));
}

static bool IsNullLiteral(const Expr* e) {
  return e->kind == ExprKind::kIdentifier && e->text == "null";
}

static bool PatternItemsConstant(const Expr* e, const ScopeMap& values) {
  if (e->kind == ExprKind::kCast &&
      e->lhs->kind == ExprKind::kAssignmentPattern)
    return PatternItemsConstant(e->lhs, values);
  if (e->kind != ExprKind::kAssignmentPattern)
    return IsNullLiteral(e) || ConstEvalInt(e, values).has_value() ||
           ConstEvalReal(e, values).has_value();
  return std::ranges::all_of(e->elements, [&values](const Expr* item) {
    return PatternItemsConstant(item, values);
  });
}

static bool MentionsFormalOrSpecparam(const Expr* pexpr,
                                      const ClassParamRegistration& reg) {
  if (reg.specparams != nullptr && ExprMentionsAny(pexpr, *reg.specparams))
    return true;
  return ExprMentionsAny(pexpr, reg.formals);
}

static void ReportNonConstantClassParam(std::string_view pname,
                                        const Expr* pexpr,
                                        ClassParamRegistration& reg) {
  if (MentionsFormalOrSpecparam(pexpr, reg)) return;
  reg.diag.Error(pexpr->range.start,
                 std::format("class parameter '{}' value is not a constant "
                             "expression",
                             pname),
                 Subclause("6.20.2"));
}

static void RecordClassParam(std::string_view pname, const Expr* pexpr,
                             const DataType& type,
                             const std::vector<Expr*>& dims,
                             ClassParamRegistration& reg) {
  if (!pexpr || ContainsDollar(pexpr)) return;
  bool is_array = !dims.empty() || pexpr->kind == ExprKind::kAssignmentPattern;
  bool is_real = !is_array && HoldsRealValue(type, pexpr);
  std::optional<int64_t> val;
  if (!is_real && !is_array)
    val = FoldParamValueRoundingReal(pexpr, type, reg.values);
  bool constant = is_array  ? pexpr->kind != ExprKind::kAssignmentPattern ||
                                  PatternItemsConstant(pexpr, reg.values)
                  : is_real ? ConstEvalReal(pexpr, reg.values).has_value()
                            : val.has_value() || IsNullLiteral(pexpr);
  if (!constant) {
    ReportNonConstantClassParam(pname, pexpr, reg);
    return;
  }
  RegisterUnitParamValue({.scope = reg.key_prefix,
                          .name = pname,
                          .value = pexpr,
                          .type = type,
                          .dims = dims,
                          .values = reg.values,
                          .module = reg.module,
                          .module_scopes = reg.scopes,
                          .typedefs = reg.typedefs});
  if (is_array || is_real || !val) return;
  auto* qname = reg.arena.Create<std::string>(std::string(reg.key_prefix) +
                                              "." + std::string(pname));
  reg.cu_param_scope[*qname] = *val;
  reg.values[pname] = *val;
  auto reading = TwoStateReading(pexpr, type, reg.values, *val);
  SetTwoStateReading(reg.values, pname, reading);
  SetTwoStateReading(reg.cu_param_scope, *qname, reading);
}

static const std::vector<Expr*>& PortParamDims(const ClassDecl& cls,
                                               std::string_view pname) {
  static const std::vector<Expr*> kNoDims;
  auto it = cls.param_port_unpacked_dims.find(pname);
  return it != cls.param_port_unpacked_dims.end() ? it->second : kNoDims;
}

static void BindEnumConstants(const DataType& type,
                              ClassParamRegistration& reg) {
  const DataType kBase = InOuterScopes(
      InClassScope(EnumBaseType(type), *reg.cls, reg.type_scope), reg);
  const bool kFourStates =
      Is4stateType(kBase, reg.typedefs != nullptr ? *reg.typedefs
                                                  : RegisteredTypedefsOrNone());
  for (const auto& m :
       FoldEnumMembers(type.enum_members, reg.values, reg.arena)) {
    BindDeclaredConstant(reg.values, m.name, m.value);
    BindDeclaredConstant(
        reg.cu_param_scope,
        *reg.arena.Create<std::string>(std::string(reg.key_prefix) + "." +
                                       std::string(m.name)),
        m.value);
    RegisterUnitEnumConstant({.scope = reg.key_prefix,
                              .name = m.name,
                              .written = m.written,
                              .holds_four_states = kFourStates,
                              .module = reg.module,
                              .module_scopes = reg.scopes});
  }
}

static void RegisterOneClassParams(ClassParamRegistration& reg) {
  UnitNamePrefixGuard prefix_guard(reg.key_prefix);
  const EnumTypeVisitor kBind = [&reg](std::string_view, const DataType& type) {
    BindEnumConstants(type, reg);
  };
  const auto& params = reg.cls->params;
  const auto& types = reg.cls->param_types;
  for (size_t i = 0; i < params.size(); ++i) {
    const auto& [kPname, kPexpr] = params[i];
    ForEachEnumTypeIn(types.at(i), kBind);
    if (reg.cls->type_param_names.count(kPname)) continue;
    RecordClassParam(kPname, kPexpr, InOuterScopes(types.at(i), reg),
                     PortParamDims(*reg.cls, kPname), reg);
  }
  for (size_t k = 0; k < reg.cls->members.size(); ++k) {
    const ClassMember* m = reg.cls->members[k];
    ForEachEnumTypeOfMember(*m, kBind);
    if (m->kind != ClassMemberKind::kProperty || !m->is_param) continue;
    DataType type = ThroughOwnTypedefs(
        InClassScope(m->data_type, *reg.cls, reg.type_scope), reg, k);
    RecordClassParam(m->name, m->init_expr, type, m->unpacked_dims, reg);
  }
}

static void RegisterClassTreeParams(ClassParamRegistration& reg) {
  RegisterOneClassParams(reg);
  for (const auto* m : reg.cls->members) {
    if (m->kind != ClassMemberKind::kClassDecl) continue;
    const ClassDecl* inner = m->nested_class;
    auto* prefix = reg.arena.Create<std::string>(
        std::string(reg.key_prefix) + "." + std::string(inner->name));
    auto* scope = reg.arena.Create<std::string>(
        std::string(reg.type_scope) + "::" + std::string(inner->name));
    std::unordered_set<std::string_view> formals = ClassParamNames(inner);
    formals.insert(reg.formals.begin(), reg.formals.end());
    ClassParamRegistration nested{.cls = inner,
                                  .formals = std::move(formals),
                                  .key_prefix = *prefix,
                                  .type_scope = *scope,
                                  .values = reg.values,
                                  .cu_param_scope = reg.cu_param_scope,
                                  .arena = reg.arena,
                                  .diag = reg.diag,
                                  .specparams = reg.specparams,
                                  .module = reg.module,
                                  .scopes = reg.scopes,
                                  .typedefs = reg.typedefs,
                                  .outer = &reg,
                                  .unit = reg.unit};
    RegisterClassTreeParams(nested);
  }
}

ScopeMap WithUnitScopedNames(ScopeMap scope, Arena& arena) {
  const ScopeMap kUnit = scope;
  for (const auto& [kName, kVal] : kUnit) {
    if (kName.find('.') != std::string_view::npos ||
        kName.find("::") != std::string_view::npos)
      continue;
    const std::string_view kKey =
        *arena.Create<std::string>("$unit::" + std::string(kName));
    scope[kKey] = kVal;
    SetTwoStateReading(scope, kKey, RecordedTwoStateReading(kUnit, kName));
  }
  return scope;
}

static bool HoldsAParameterizedClass(const ClassDecl& cls) {
  return !cls.params.empty() ||
         std::ranges::any_of(cls.members, [](const ClassMember* m) {
           return m->kind == ClassMemberKind::kClassDecl &&
                  HoldsAParameterizedClass(*m->nested_class);
         });
}

template <typename Name>
static Name CopiedOrNone(const Name* names) {
  return names != nullptr ? *names : Name{};
}

static void RecordDeclarationScope(
    const ClassParamRegistration& reg,
    std::shared_ptr<const NamesAroundClass> names) {
  RecordClassDeclarationScope(*reg.cls,
                              {.values = reg.values,
                               .module = reg.module,
                               .module_scopes = CopiedOrNone(reg.scopes),
                               .names = std::move(names)});
}

void RegisterClassParams(CompilationUnit* unit, ScopeMap& cu_param_scope,
                         Arena& arena, DiagEngine& diag) {
  const auto kNames = std::make_shared<const NamesAroundClass>(NamesAroundClass{
      .typedefs = RegisteredTypedefsOrNone(),
      .aggregate_typedefs = CopiedOrNone(RegisteredAggregateTypedefNames()),
      .typedef_dims = RegisteredTypedefDimsOrNone(),
      .functions = PackageConstFuncs(unit, arena),
      .classes = ClassesByName(unit->classes)});
  for (auto* cls : unit->classes) {
    ClassParamRegistration reg{
        .cls = cls,
        .formals = ClassParamNames(cls),
        .key_prefix = cls->name,
        .type_scope = cls->name,
        .values = UnitConstants(WithUnitScopedNames(cu_param_scope, arena),
                                UnitItemsBefore(unit, cls->range.start)),
        .cu_param_scope = cu_param_scope,
        .arena = arena,
        .diag = diag,
        .specparams = nullptr,
        .module = nullptr,
        .scopes = nullptr,
        .typedefs = nullptr,
        .outer = nullptr,
        .unit = unit};
    if (HoldsAParameterizedClass(*cls)) RecordDeclarationScope(reg, kNames);
    RegisterClassTreeParams(reg);
  }
}

void RegisterModuleClassParams(const ClassDecl* cls,
                               const ModuleClassScope& module_scope,
                               ScopeMap& cu_param_scope, Arena& arena,
                               DiagEngine& diag) {
  ClassParamRegistration reg{.cls = cls,
                             .formals = ClassParamNames(cls),
                             .key_prefix = cls->name,
                             .type_scope = cls->name,
                             .values = module_scope.values,
                             .cu_param_scope = cu_param_scope,
                             .arena = arena,
                             .diag = diag,
                             .specparams = &module_scope.specparams,
                             .module = module_scope.module,
                             .scopes = &module_scope.scopes,
                             .typedefs = &module_scope.typedefs,
                             .outer = nullptr,
                             .unit = nullptr};
  if (HoldsAParameterizedClass(*cls)) {
    RecordDeclarationScope(
        reg, std::make_shared<const NamesAroundClass>(NamesAroundClass{
                 .typedefs = module_scope.typedefs,
                 .aggregate_typedefs =
                     CopiedOrNone(RegisteredAggregateTypedefNames()),
                 .typedef_dims = RegisteredTypedefDimsOrNone(),
                 .functions = CopiedOrNone(RegisteredConstFuncs()),
                 .classes = CopiedOrNone(RegisteredParamClasses())}));
  }
  RegisterClassTreeParams(reg);
}

bool ExprMentionsAny(const Expr* e,
                     const std::unordered_set<std::string_view>& names) {
  if (!e) return false;
  if (!e->text.empty() && names.count(e->text)) return true;
  if (!e->callee.empty() && names.count(e->callee)) return true;
  for (const Expr* child :
       {e->lhs, e->rhs, e->condition, e->true_expr, e->false_expr, e->base,
        e->index, e->index_end, e->with_expr, e->stream_range}) {
    if (ExprMentionsAny(child, names)) return true;
  }
  for (const Expr* arg : e->args) {
    if (ExprMentionsAny(arg, names)) return true;
  }
  for (const Expr* elem : e->elements) {
    if (ExprMentionsAny(elem, names)) return true;
  }
  return false;
}

static bool NamesUnboundedParam(const Expr* e) {
  if (e->kind != ExprKind::kIdentifier) return false;
  const RtlirParamDecl* pd = RegisteredParamNamed(e->text);
  return pd != nullptr && pd->is_unbounded;
}

std::unordered_set<std::string_view> NonIntegralParamNames(
    const std::vector<ModuleItem*>* items, const ScopeMap& values) {
  std::unordered_set<std::string_view> names;
  for (const auto* item : *items) {
    if (item->kind != ModuleItemKind::kParamDecl) continue;
    const Expr* v = item->init_expr;
    if (v == nullptr) continue;
    bool names_one = v->kind == ExprKind::kIdentifier && names.count(v->text);
    bool is_real = HasRealOperand(v) && ConstEvalReal(v, values);
    if (IsLoneDollar(v) || names_one || is_real) names.insert(item->name);
  }
  return names;
}

bool IsConstantClassParamValue(const Expr* e, const ScopeMap& scope) {
  if (e->kind == ExprKind::kAssignmentPattern)
    return PatternItemsConstant(e, scope);
  return ContainsDollar(e) || NamesUnboundedParam(e) ||
         ConstEvalInt(e, scope) || ConstEvalReal(e, scope);
}

std::unordered_set<std::string_view> ClassParamNames(const ClassDecl* cls) {
  std::unordered_set<std::string_view> names = cls->type_param_names;
  for (const auto& [kPname, kPexpr] : cls->params) names.insert(kPname);
  for (const auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kProperty && m->is_param)
      names.insert(m->name);
  }
  return names;
}

}  // namespace delta
