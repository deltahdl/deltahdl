#include "elaborator/packed_bound_rules.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/constant_function_calls.h"
#include "elaborator/constant_xz_bits.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/system_function_types.h"
#include "elaborator/type_eval.h"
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

struct Dependence {
  bool always = false;
  std::vector<std::string_view> on = {};

  void Add(const Dependence& other) {
    always = always || other.always;
    on.insert(on.end(), other.on.begin(), other.on.end());
  }
};

using ConstantDependences = std::unordered_map<const Expr*, Dependence>;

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

class PackedBoundWalk : public ScopedWalk {
 public:
  PackedBoundWalk(const CompilationUnit& unit, const TypedefMap& typedefs,
                  OpenPackedBounds& open, DiagEngine& diag)
      : ScopedWalk(unit),
        typedefs_(typedefs),
        open_(open),
        diag_(diag),
        functions_(ScopesForLocals()) {}

 private:
  void VisitExpr(const Expr& e, const NameScope& scope) override {
    if (e.kind == ExprKind::kSelect && SpellsType(e, scope)) {
      VisitType(TypeSpelledBy(&e), e.range.start, scope);
    }
  }

  void VisitClass(const ClassDecl&, const NameScope&) override {}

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

  void VisitType(const DataType& type, SourceLoc,
                 const NameScope& scope) override {
    const std::vector<const Expr*> kBounds = BoundsOf(type);
    if (kBounds.empty()) return;
    module_ = &scope;
    while (module_ != nullptr && module_->module == nullptr) {
      module_ = module_->outer;
    }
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
    const NameScope* at = &scope;
    while (at->items == nullptr) at = at->outer;
    open_[at->items].push_back(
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
    if (constant.where == module_) {
      into.on.push_back(name);
      return;
    }
    if (constant.where->module != nullptr) return;
    if (known.try_emplace(constant.constant_value).second) {
      Dependence value;
      (this->*judge)(constant.constant_value, *constant.where, value);
      known[constant.constant_value] = value;
    }
    into.Add(known[constant.constant_value]);
  }

  bool HoldsFourStates(const Expr& name, const NameScope& scope) {
    const DataType* written = Scopes().ValueOf(name, scope).written;
    return written != nullptr && Is4stateType(*written, typedefs_);
  }

  void JudgeUnknownBits(const Expr* e, const NameScope& scope, Dependence& xz) {
    const bool kWritten = ValueReachesXZ(e, [&](const Expr* name) {
      const ValueSymbol kNamed = Scopes().SymbolNamedBy(*name, scope);
      if (kNamed.constant == ConstantKind::kParameter &&
          kNamed.type != nullptr && HoldsFourStates(*name, scope)) {
        FollowConstant(kNamed, name->text, &PackedBoundWalk::JudgeUnknownBits,
                       unknown_, xz);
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

  const Expr* ValueGiven(const Expr& access, const ValueSymbol& param) {
    const Expr& prefix = *access.lhs;
    const std::string_view kName = access.rhs->text;
    const auto kNamed = std::ranges::find(prefix.arg_names, kName);
    if (kNamed != prefix.arg_names.end()) {
      return prefix.elements[kNamed - prefix.arg_names.begin()];
    }
    const auto& ports = param.where->cls->params;
    const auto kDeclared = std::ranges::find(
        ports, kName, &std::pair<std::string_view, Expr*>::first);
    const auto kPort = static_cast<std::size_t>(kDeclared - ports.begin());
    return kPort < prefix.elements.size() && prefix.arg_names[kPort].empty()
               ? prefix.elements[kPort]
               : nullptr;
  }

  void JudgeRealClassParam(const Expr& e, const ValueSymbol& param,
                           const NameScope& scope, Dependence& real) {
    if (e.kind != ExprKind::kMemberAccess ||
        Scopes().ClassNamed(e.lhs->text, scope) != param.where->cls) {
      return;
    }
    const Expr* given = ValueGiven(e, param);
    if (given != nullptr) {
      JudgeReal(given, scope, real);
    } else {
      JudgeReal(param.constant_value, *param.where, real);
    }
  }

  void JudgeRealOperand(const Expr& e, const NameScope& scope,
                        Dependence& real) {
    if (HoldsReal(e, scope)) real.always = true;
    if (!IsScopedName(e)) return;
    const ValueSymbol kNamed = Scopes().SymbolNamedBy(e, scope);
    if (kNamed.constant != ConstantKind::kParameter ||
        !TakesTheTypeOfItsValue(kNamed)) {
      return;
    }
    if (kNamed.is_overridable && kNamed.where->cls != nullptr) {
      JudgeRealClassParam(e, kNamed, scope, real);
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
};

}  // namespace

void ReportPackedBounds(const CompilationUnit& unit, const TypedefMap& typedefs,
                        OpenPackedBounds& open, DiagEngine& diag) {
  PackedBoundWalk(unit, typedefs, open, diag).WalkUnit(unit);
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
