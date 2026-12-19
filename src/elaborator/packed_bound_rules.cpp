#include "elaborator/packed_bound_rules.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <map>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/class_parameter_flow.h"
#include "elaborator/class_specialization_walk.h"
#include "elaborator/const_eval.h"
#include "elaborator/constant_function_calls.h"
#include "elaborator/constant_xz_bits.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/system_function_types.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_parameter_values.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/value_scopes.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

constexpr auto kRealTypeNames =
    std::to_array<std::string_view>({"real", "shortreal", "realtime"});

constexpr auto kVectorTypeNames =
    std::to_array<std::string_view>({"bit", "logic", "reg"});

constexpr auto kArithmeticOperators =
    std::to_array({TokenKind::kPlus, TokenKind::kMinus, TokenKind::kStar,
                   TokenKind::kSlash, TokenKind::kPower});

template <typename Item>
void AddMissing(const std::vector<Item>& from, std::vector<Item>& into) {
  for (const Item& item : from) {
    if (!std::ranges::contains(into, item)) into.push_back(item);
  }
}

struct Dependence {
  bool always = false;
  std::vector<std::string_view> on = {};
  std::vector<ClassParameter> given = {};

  void Add(const Dependence& other) {
    always = always || other.always;
    AddMissing(other.on, on);
    AddMissing(other.given, given);
  }
};

struct Specialization {
  const ClassDecl& cls;
  std::unordered_map<std::string_view, const Expr*> written;
  const NameScope& scope;
  std::unordered_map<std::string_view, Dependence> taken;
};

struct SpecializedValue {
  ClassParameter parameter;
  Dependence value;
  const std::vector<ModuleItem*>* items;
};

std::size_t PlaceOf(const ClassDecl& cls, std::string_view parameter) {
  return static_cast<std::size_t>(
      std::ranges::find(cls.params, parameter,
                        &std::pair<std::string_view, Expr*>::first) -
      cls.params.begin());
}

std::unordered_map<std::string_view, const Expr*> ValuesWritten(
    const ClassDecl& cls, const std::vector<DataType>& assignments) {
  std::unordered_map<std::string_view, const Expr*> written;
  for (std::size_t i = 0; i < assignments.size(); ++i) {
    if (WritesValueArgument(&cls, assignments[i], i)) {
      written[AssignedParameter(cls, assignments[i], i)] =
          assignments[i].type_ref_expr;
    }
  }
  return written;
}

const std::vector<ModuleItem*>* ItemsAround(const NameScope& scope) {
  const NameScope* at = &scope;
  while (at->items == nullptr) at = at->outer;
  return at->items;
}

using ConstantDependences = std::unordered_map<const Expr*, Dependence>;

using DefaultDependences =
    std::map<std::pair<ClassParameter, const NameScope*>, Dependence>;

struct Findings {
  Dependence xz = {};
  Dependence real = {};
  Dependence variable = {};
};

bool IsScopedName(const Expr& e) {
  return e.kind == ExprKind::kIdentifier ||
         (e.kind == ExprKind::kMemberAccess && e.is_scope_resolution);
}

bool TakesTheTypeOfItsValue(const ValueSymbol& parameter) {
  return parameter.type->kind == DataTypeKind::kImplicit &&
         parameter.type->packed_dim_left == nullptr &&
         !parameter.type->is_signed;
}

std::vector<const Expr*> BoundsOf(const DataType& type) {
  std::vector<const Expr*> bounds = {
      type.packed_dim_left, type.packed_dim_right, type.enum_base_name_dim_left,
      type.enum_base_name_dim_right};
  for (const auto& [kLeft, kRight] : type.extra_packed_dims) {
    bounds.push_back(kLeft);
    bounds.push_back(kRight);
  }
  std::erase(bounds, nullptr);
  return bounds;
}

void ReportUnknownBits(SourceLoc loc, DiagEngine& diag) {
  diag.ErrorOnce(loc, "packed dimension range shall not contain x or z",
                 Subclause("7.4.1"));
}

void ReportNoConstantInteger(SourceLoc loc, DiagEngine& diag) {
  diag.ErrorOnce(loc,
                 "packed dimension range shall be a constant integer "
                 "expression",
                 Subclause("7.4.1"));
}

class PackedBoundWalk : public ClassSpecializationWalk {
 public:
  PackedBoundWalk(const CompilationUnit& unit, const TypedefMap& typedefs,
                  OpenPackedBounds& open, DiagEngine& diag)
      : ClassSpecializationWalk(unit),
        typedefs_(typedefs),
        open_(open),
        diag_(diag),
        functions_(ScopesForLocals()) {}

  void ReportSpecializedBounds() {
    for (const SpecializedValue& given : unknown_values_) {
      for (const SourceLoc kBound :
           unknown_flow_.BoundsReached(given.parameter)) {
        if (given.value.always) ReportUnknownBits(kBound, diag_);
        LeaveOpen(given, {.loc = kBound, .xz_if = given.value.on});
      }
    }
    for (const SpecializedValue& given : real_values_) {
      for (const SourceLoc kBound : real_flow_.BoundsReached(given.parameter)) {
        if (given.value.always) ReportNoConstantInteger(kBound, diag_);
        LeaveOpen(given, {.loc = kBound, .real_if = given.value.on});
      }
    }
  }

 private:
  void LeaveOpen(const SpecializedValue& given, OpenPackedBound bound) {
    if (!given.value.on.empty()) open_[given.items].push_back(std::move(bound));
  }

  void VisitExpr(const Expr& e, const NameScope& scope) override {
    ClassSpecializationWalk::VisitExpr(e, scope);
    if (e.kind == ExprKind::kSelect && SpellsType(e, scope)) {
      VisitType(TypeSpelledBy(&e), e.range.start, scope);
    }
  }

  void VisitSpecialization(const ClassDecl& cls,
                           const std::vector<DataType>& assignments,
                           const SpecializationSite& site) override {
    EnterModuleAround(site.scope);
    const auto kKeepEach = [&](JudgeValue judge, const Kept& into) {
      Specialization specialized{
          cls, ValuesWritten(cls, assignments), site.values, {}};
      for (const auto& [kName, kDefault] : cls.params) {
        Keep({&cls, kName}, ValueTaken(specialized, kName, judge), site.scope,
             into);
      }
    };
    kKeepEach(&PackedBoundWalk::JudgeUnknownBits,
              {unknown_flow_, unknown_values_});
    kKeepEach(&PackedBoundWalk::JudgeReal, {real_flow_, real_values_});
  }

  struct Kept {
    ClassParameterFlow& flow;
    std::vector<SpecializedValue>& values;
  };

  static void Keep(const ClassParameter& parameter, const Dependence& value,
                   const NameScope& scope, const Kept& into) {
    for (const ClassParameter& given : value.given) {
      into.flow.Pass(given, parameter);
    }
    if (value.always || !value.on.empty()) {
      into.values.push_back({.parameter = parameter,
                             .value = value,
                             .items = ItemsAround(scope)});
    }
  }

  void EnterModuleAround(const NameScope& scope) {
    module_ = &scope;
    while (module_ != nullptr && module_->module == nullptr) {
      module_ = module_->outer;
    }
  }

  bool SpellsType(const Expr& e, const NameScope& scope) {
    const Expr* head = &e;
    while (head != nullptr && head->kind == ExprKind::kSelect) {
      head = head->base;
    }
    if (head == nullptr || !IsScopedName(*head)) return false;
    const ValueSymbol kNamed = Scopes().SymbolNamedBy(*head, scope);
    return kNamed.kind == SymbolKind::kType ||
           std::ranges::contains(kVectorTypeNames, head->text);
  }

  void VisitType(const DataType& type, SourceLoc loc,
                 const NameScope& scope) override {
    ClassSpecializationWalk::VisitType(type, loc, scope);
    const std::vector<const Expr*> kBounds = BoundsOf(type);
    if (kBounds.empty()) return;
    EnterModuleAround(scope);
    for (const Expr* bound : kBounds) JudgeBound(*bound, scope);
  }

  void JudgeBound(const Expr& bound, const NameScope& scope) {
    Findings found;
    JudgeUnknownBits(&bound, scope, found.xz);
    if (bound.kind != ExprKind::kIntegerLiteral) {
      JudgeReads(&bound, scope, found.variable);
      JudgeReal(&bound, scope, found.real);
    }
    const SourceLoc kLoc = bound.range.start;
    for (const ClassParameter& given : found.xz.given) {
      unknown_flow_.KeepBound(given, kLoc);
    }
    for (const ClassParameter& given : found.real.given) {
      real_flow_.KeepBound(given, kLoc);
    }
    AddDefaults(found.xz);
    if (found.xz.always) ReportUnknownBits(kLoc, diag_);
    if (found.variable.always || found.real.always ||
        functions_.CallsNonConstantFunction(&bound, scope)) {
      ReportNoConstantInteger(kLoc, diag_);
    }
    KeepOpen(found, kLoc, scope);
  }

  void KeepOpen(const Findings& found, SourceLoc loc, const NameScope& scope) {
    const std::size_t kWaiting =
        found.xz.on.size() + found.real.on.size() + found.variable.on.size();
    if (kWaiting == 0) return;
    open_[ItemsAround(scope)].push_back(
        {loc, found.xz.on, found.real.on, found.variable.on});
  }

  void JudgeReads(const Expr* e, const NameScope& scope, Dependence& variable) {
    if (e == nullptr) return;
    if (IsScopedName(*e)) {
      JudgeName(*e, scope, variable);
      return;
    }
    if (e->kind == ExprKind::kMemberAccess) return;
    if (e->kind == ExprKind::kSystemCall) {
      if (IsConstantWhateverItsArguments(e)) return;
      if (!IsConstantSysFunc(e->callee)) variable.always = true;
    }
    ForEachExprChild(e, [&](const Expr* child) {
      if (e->kind == ExprKind::kCall && child == e->lhs) return;
      if (std::ranges::contains(e->pattern_keys, child)) return;
      JudgeReads(child, scope, variable);
    });
  }

  void JudgeName(const Expr& name, const NameScope& scope,
                 Dependence& variable) {
    const ValueSymbol kNamed = Scopes().SymbolNamedBy(name, scope);
    if (kNamed.is_checker_formal) {
      variable.on.push_back(name.text);
    } else if (kNamed.is_variable && kNamed.declared_at.IsValid() &&
               PrecedesInText(name.range.start, kNamed.declared_at) &&
               Scopes().Declares(name.text, *kNamed.where->outer)) {
      JudgeName(name, *kNamed.where->outer, variable);
    } else if (kNamed.is_variable) {
      variable.always = true;
    }
  }

  using JudgeValue = void (PackedBoundWalk::*)(const Expr*, const NameScope&,
                                               Dependence&);

  void FollowConstant(const ValueSymbol& constant, std::string_view name,
                      JudgeValue judge, ConstantDependences& known,
                      Dependence& into) {
    const bool kOverridable = constant.constant == ConstantKind::kParameter;
    if (kOverridable && constant.where == module_) {
      into.on.push_back(name);
      return;
    }
    if (kOverridable && constant.where->module != nullptr) return;
    if (known.try_emplace(constant.constant_value).second) {
      Dependence value;
      (this->*judge)(constant.constant_value, *constant.where, value);
      known[constant.constant_value] = value;
    }
    into.Add(known[constant.constant_value]);
  }

  const Dependence& DefaultOf(const ClassParameter& parameter,
                              JudgeValue judge) {
    DefaultDependences& known = judge == &PackedBoundWalk::JudgeUnknownBits
                                    ? unknown_defaults_
                                    : real_defaults_;
    const auto [kAt, kFresh] = known.try_emplace(std::pair{parameter, module_});
    if (kFresh) {
      const NameScope& scope = Scopes().ClassScope(*parameter.cls);
      Dependence value;
      (this->*judge)(scope.names.at(parameter.name).constant_value, scope,
                     value);
      kAt->second = std::move(value);
    }
    return kAt->second;
  }

  void AddDefaults(Dependence& found) {
    for (std::size_t i = 0; i < found.given.size(); ++i) {
      const ClassParameter kParameter = found.given[i];
      found.Add(DefaultOf(kParameter, &PackedBoundWalk::JudgeUnknownBits));
    }
  }

  const Dependence& ValueTaken(Specialization& specialized,
                               std::string_view parameter, JudgeValue judge) {
    const auto [kAt, kFresh] = specialized.taken.try_emplace(parameter);
    Dependence& value = kAt->second;
    if (kFresh) value = ValueGiven(specialized, parameter, judge);
    return value;
  }

  Dependence ValueGiven(Specialization& specialized, std::string_view parameter,
                        JudgeValue judge) {
    if (const auto kWritten = specialized.written.find(parameter);
        kWritten != specialized.written.end()) {
      Dependence value;
      (this->*judge)(kWritten->second, specialized.scope, value);
      return value;
    }
    return Substituted(DefaultOf({&specialized.cls, parameter}, judge),
                       specialized, PlaceOf(specialized.cls, parameter), judge);
  }

  Dependence Substituted(const Dependence& value, Specialization& specialized,
                         std::size_t before, JudgeValue judge) {
    Dependence taken{.always = value.always, .on = value.on};
    for (const ClassParameter& given : value.given) {
      if (given.cls != &specialized.cls) {
        taken.given.push_back(given);
      } else if (PlaceOf(specialized.cls, given.name) < before) {
        taken.Add(ValueTaken(specialized, given.name, judge));
      }
    }
    return taken;
  }

  Dependence ValueThrough(Specialization& prefix,
                          const ClassParameter& parameter, JudgeValue judge) {
    if (&prefix.cls == parameter.cls) {
      return ValueTaken(prefix, parameter.name, judge);
    }
    const NameScope& scope = Scopes().ClassScope(prefix.cls);
    const ClassDecl* base = BaseOf(prefix.cls, scope);
    if (base == nullptr) return {};
    const NameScope kHeader = HeaderScopeOf(prefix.cls, scope);
    Specialization specialized_base{
        *base,
        ValuesWritten(*base, prefix.cls.base_class_type_params),
        kHeader,
        {}};
    return Substituted(ValueThrough(specialized_base, parameter, judge), prefix,
                       prefix.cls.params.size(), judge);
  }

  void JudgeClassParam(const Expr& e, const ValueSymbol& param,
                       const NameScope& scope, JudgeValue judge,
                       Dependence& into) {
    if (e.kind != ExprKind::kMemberAccess) {
      into.given.push_back({param.where->cls, e.text});
      return;
    }
    const ClassDecl* prefix = Scopes().ClassNamed(e.lhs->text, scope);
    if (prefix == nullptr) return;
    Specialization specialized{
        *prefix,
        ValuesWritten(*prefix, SpecializationArguments(*e.lhs)),
        scope,
        {}};
    into.Add(ValueThrough(specialized, {param.where->cls, e.rhs->text}, judge));
  }

  static bool IsSetBySpecialization(const ValueSymbol& constant) {
    return constant.is_overridable && constant.where->cls != nullptr;
  }

  bool HoldsFourStates(const Expr& name, const NameScope& scope) {
    const DataType* written = Scopes().ValueOf(name, scope).written;
    return written != nullptr && Is4stateType(*written, typedefs_);
  }

  const NameScope* ScopeSeeing(const Expr& name, const NameScope* scope) {
    if (name.kind != ExprKind::kIdentifier) return scope;
    const ValueSymbol kNamed = Scopes().SymbolNamedBy(name, *scope);
    if (kNamed.constant != ConstantKind::kParameter ||
        !kNamed.declared_at.IsValid() || kNamed.where == nullptr ||
        !PrecedesInText(name.range.start, kNamed.declared_at) ||
        !Scopes().Declares(name.text, *kNamed.where->outer)) {
      return scope;
    }
    return ScopeSeeing(name, kNamed.where->outer);
  }

  void JudgeUnknownBits(const Expr* e, const NameScope& scope, Dependence& xz) {
    const bool kWritten = ValueReachesXZ(e, [&](const Expr* name) {
      const NameScope& at = *ScopeSeeing(*name, &scope);
      const ValueSymbol kNamed = Scopes().SymbolNamedBy(*name, at);
      if ((kNamed.constant == ConstantKind::kParameter ||
           kNamed.constant == ConstantKind::kEnumConstant) &&
          kNamed.type != nullptr && HoldsFourStates(*name, at)) {
        if (IsSetBySpecialization(kNamed)) {
          JudgeClassParam(*name, kNamed, at, &PackedBoundWalk::JudgeUnknownBits,
                          xz);
        } else {
          FollowConstant(kNamed, name->text, &PackedBoundWalk::JudgeUnknownBits,
                         unknown_, xz);
        }
      }
      return false;
    });
    xz.always = xz.always || kWritten;
  }

  bool CastsToReal(const Expr& cast, const NameScope& scope) {
    Expr type;
    type.kind = ExprKind::kIdentifier;
    type.text = cast.text.empty() ? ExprIdent(cast.rhs) : cast.text;
    return std::ranges::contains(kRealTypeNames, type.text) ||
           (Scopes().SymbolNamedBy(type, scope).kind == SymbolKind::kType &&
            HoldsReal(type, scope));
  }

  bool HoldsReal(const Expr& e, const NameScope& scope) {
    return IsRealType(Scopes().ValueOf(e, scope).kind);
  }

  void JudgeReal(const Expr* e, const NameScope& scope, Dependence& real) {
    if (e == nullptr) return;
    switch (e->kind) {
      case ExprKind::kRealLiteral:
      case ExprKind::kTimeLiteral:
        real.always = true;
        return;
      case ExprKind::kUnary:
      case ExprKind::kBinary:
        if (!std::ranges::contains(kArithmeticOperators, e->op)) return;
        JudgeReal(e->lhs, scope, real);
        JudgeReal(e->rhs, scope, real);
        return;
      case ExprKind::kTernary:
        JudgeReal(e->true_expr, scope, real);
        JudgeReal(e->false_expr, scope, real);
        return;
      case ExprKind::kCast:
        real.always = real.always || CastsToReal(*e, scope);
        return;
      case ExprKind::kSystemCall:
        real.always = real.always ||
                      std::ranges::contains(kRealSystemFunctions, e->callee);
        return;
      default:
        JudgeRealOperand(*e, scope, real);
        return;
    }
  }

  void JudgeRealOperand(const Expr& e, const NameScope& scope,
                        Dependence& real) {
    const NameScope& at = *ScopeSeeing(e, &scope);
    if (HoldsReal(e, at)) real.always = true;
    if (!IsScopedName(e)) return;
    const ValueSymbol kNamed = Scopes().SymbolNamedBy(e, at);
    if (kNamed.constant != ConstantKind::kParameter ||
        !TakesTheTypeOfItsValue(kNamed)) {
      return;
    }
    if (IsSetBySpecialization(kNamed)) {
      JudgeClassParam(e, kNamed, at, &PackedBoundWalk::JudgeReal, real);
    } else {
      FollowConstant(kNamed, e.text, &PackedBoundWalk::JudgeReal, real_, real);
    }
  }

  const TypedefMap& typedefs_;
  OpenPackedBounds& open_;
  DiagEngine& diag_;
  ConstantFunctionCalls functions_;
  const NameScope* module_ = nullptr;
  ConstantDependences unknown_;
  ConstantDependences real_;
  DefaultDependences unknown_defaults_;
  DefaultDependences real_defaults_;
  ClassParameterFlow unknown_flow_;
  ClassParameterFlow real_flow_;
  std::vector<SpecializedValue> unknown_values_;
  std::vector<SpecializedValue> real_values_;
};

}  // namespace

void ReportPackedBounds(const CompilationUnit& unit, const TypedefMap& typedefs,
                        OpenPackedBounds& open, DiagEngine& diag) {
  PackedBoundWalk walk(unit, typedefs, open, diag);
  walk.WalkUnit(unit);
  walk.ReportSpecializedBounds();
}

void JudgeOpenPackedBounds(
    const std::vector<OpenPackedBound>& open, const RtlirModule& mod,
    const std::function<bool(std::string_view)>& is_constant,
    DiagEngine& diag) {
  std::unordered_set<std::string_view> unknown;
  std::unordered_set<std::string_view> real;
  for (const RtlirParamDecl& param : mod.params) {
    if (param.is_type_param || !param.gen_block_prefix.empty()) continue;
    if (param.value_has_xz) unknown.insert(param.name);
    if (param.is_real_value || param.decl_is_real) real.insert(param.name);
  }
  const auto kAnyIn = [](const std::vector<std::string_view>& names,
                         const std::unordered_set<std::string_view>& set) {
    return std::ranges::any_of(
        names, [&](std::string_view name) { return set.contains(name); });
  };
  for (const OpenPackedBound& bound : open) {
    if (kAnyIn(bound.xz_if, unknown)) ReportUnknownBits(bound.loc, diag);
    if (kAnyIn(bound.real_if, real) ||
        !std::ranges::all_of(bound.variable_unless_constant, is_constant)) {
      ReportNoConstantInteger(bound.loc, diag);
    }
  }
}

}  // namespace delta
