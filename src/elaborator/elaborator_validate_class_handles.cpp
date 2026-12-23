#include <algorithm>
#include <cstddef>
#include <format>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/class_ancestry.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_classes.h"
#include "elaborator/elaborator_validate_classes_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/std_package.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "parser/parser_token_skips.h"

namespace delta {

static bool IsClassVar(const Expr* e,
                       const std::unordered_set<std::string_view>& class_vars) {
  auto name = ExprIdent(e);
  if (name.empty()) return false;
  return class_vars.count(name) != 0;
}

static bool IsAllowedClassBinaryOp(TokenKind op) {
  return op == TokenKind::kEqEq || op == TokenKind::kBangEq ||
         op == TokenKind::kEqEqEq || op == TokenKind::kBangEqEq ||
         op == TokenKind::kEqEqQuestion || op == TokenKind::kBangEqQuestion;
}

static bool AnyInterfaceDerivedFrom(const ClassDecl* cls, std::string_view b,
                                    const CompilationUnit* unit) {
  for (const auto& iface : cls->implements_types) {
    if (IsClassDerivedFrom(iface.name, b, unit)) return true;
  }
  for (const auto& iface : cls->extends_interfaces) {
    if (IsClassDerivedFrom(iface.name, b, unit)) return true;
  }
  return false;
}

bool SpecializationDerivesFrom(const ClassDecl* cls,
                               const std::vector<DataType>* args,
                               std::string_view base,
                               const AncestryTables& tables) {
  const ClassChain kChain = ChainOf(cls, args, tables);
  if (!kChain.complete || kChain.undeclared_base == base) return true;
  return std::ranges::any_of(kChain.classes, [&](const ClassDecl* c) {
    return (c != cls && c->name == base) ||
           AnyInterfaceDerivedFrom(c, base, tables.unit);
  });
}

bool HandleDerivesFrom(const HandleType& handle, std::string_view base,
                       const AncestryTables& tables) {
  return handle.name == base ||
         SpecializationDerivesFrom(FindClassDecl(handle.name, tables.unit),
                                   handle.args, base, tables);
}

bool IsClassDerivedFrom(std::string_view a, std::string_view b,
                        const CompilationUnit* unit) {
  return HandleDerivesFrom({a, nullptr}, b, {unit, nullptr});
}

static const Expr* TypedConstructorScope(const Expr* rhs) {
  if (!rhs) return nullptr;
  const Expr* access = nullptr;
  if (rhs->kind == ExprKind::kMemberAccess) {
    access = rhs;
  } else if (rhs->kind == ExprKind::kCall && rhs->lhs &&
             rhs->lhs->kind == ExprKind::kMemberAccess) {
    access = rhs->lhs;
  }
  if (!access) return nullptr;
  if (!access->lhs || access->lhs->kind != ExprKind::kIdentifier)
    return nullptr;
  if (!access->rhs || access->rhs->kind != ExprKind::kIdentifier)
    return nullptr;
  if (access->rhs->text != "new") return nullptr;
  return access->lhs;
}

static std::string_view TypedConstructorScopeType(const Expr* rhs) {
  const Expr* scope = TypedConstructorScope(rhs);
  return scope == nullptr ? std::string_view() : scope->text;
}

struct ClassHandleTables {
  const std::unordered_set<std::string_view>& class_vars;
  const std::unordered_map<std::string_view, std::string_view>& class_var_types;
  const HandleArgs& class_var_args;
  const std::unordered_map<std::string_view, DataTypeKind>& var_types;
  const std::unordered_set<std::string_view>& keyword_typed_params;
  const CompilationUnit* unit;
  const TypedefMap& typedefs;
  std::function<bool(std::string_view)> names_class_type;

  AncestryTables Ancestry() const { return {unit, &typedefs}; }
};

static std::optional<HandleType> HandleNamed(const Expr* e,
                                             const ClassHandleTables& t) {
  const std::string_view kName = ExprIdent(e);
  auto type = t.class_var_types.find(kName);
  if (type == t.class_var_types.end()) return std::nullopt;
  return HandleType{type->second, t.class_var_args.at(kName)};
}

static bool HandleFits(const Expr* target, const Expr* value,
                       const ClassHandleTables& t) {
  const std::optional<HandleType> kTarget = HandleNamed(target, t);
  const std::optional<HandleType> kValue = HandleNamed(value, t);
  return !kTarget || !kValue ||
         HandleDerivesFrom(*kValue, kTarget->name, t.Ancestry());
}

static bool IsPlainValue(
    const Expr* e,
    const std::unordered_map<std::string_view, DataTypeKind>& types) {
  switch (e->kind) {
    case ExprKind::kIntegerLiteral:
    case ExprKind::kRealLiteral:
    case ExprKind::kStringLiteral:
    case ExprKind::kUnbasedUnsizedLiteral:
      return true;
    case ExprKind::kIdentifier: {
      auto it = types.find(e->text);
      return it != types.end() &&
             (IsIntegralType(it->second) || IsRealType(it->second));
    }
    case ExprKind::kUnary:
      return IsPlainValue(e->lhs, types);
    case ExprKind::kBinary:
      return IsPlainValue(e->lhs, types) && IsPlainValue(e->rhs, types);
    default:
      return false;
  }
}

static void CheckClassHandleAssignExpr(const Expr* e,
                                       const ClassHandleTables& t,
                                       bool lhs_class, DiagEngine& diag) {
  if (!lhs_class) {
    if (IsPlainValue(e->lhs, t.var_types)) {
      diag.Error(e->range.start,
                 "cannot assign class object handle to a non-class variable",
                 Subclause("8.4"));
    }
    return;
  }
  if (IsPlainValue(e->rhs, t.var_types)) {
    diag.Error(e->range.start,
               "cannot assign non-class value to class object handle",
               Subclause("8.4"));
    return;
  }
  if (!HandleFits(e->lhs, e->rhs, t)) {
    diag.Error(e->range.start,
               "class handle assignment requires assignment compatible types",
               Subclause("8.4"));
  }
}

static void CheckClassHandleBinary(const Expr* e, const ClassHandleTables& t,
                                   DiagEngine& diag) {
  const auto& class_vars = t.class_vars;
  const auto& class_var_types = t.class_var_types;
  const CompilationUnit* unit = t.unit;
  bool lhs_class =
      e->lhs && IsHandleOperand(e->lhs, class_vars, class_var_types, unit);
  bool rhs_class =
      e->rhs && IsHandleOperand(e->rhs, class_vars, class_var_types, unit);
  if (!lhs_class && !rhs_class) return;
  if (e->op == TokenKind::kEq) {
    CheckClassHandleAssignExpr(e, t, lhs_class, diag);
    return;
  }
  if (!IsAllowedClassBinaryOp(e->op)) {
    diag.Error(e->range.start,
               "operator is not allowed on class object handles",
               Subclause("8.4"));
  }

  if (lhs_class != rhs_class && IsAllowedClassBinaryOp(e->op) &&
      IsPlainValue(lhs_class ? e->rhs : e->lhs, t.var_types)) {
    diag.Error(e->range.start,
               "a class handle is compared only with a class handle or null",
               Subclause("11.4.5"));
  }

  if (lhs_class && rhs_class && IsAllowedClassBinaryOp(e->op)) {
    if (!HandleFits(e->lhs, e->rhs, t) && !HandleFits(e->rhs, e->lhs, t)) {
      diag.Error(e->range.start,
                 "class handle comparison requires assignment compatible "
                 "types",
                 Subclause("11.4.5"));
    }
  }
}

static void CheckClassHandleCast(const Expr* e, const ClassHandleTables& t,
                                 DiagEngine& diag) {
  const auto& class_vars = t.class_vars;
  const CompilationUnit* unit = t.unit;
  if (e->lhs && IsClassVar(e->lhs, class_vars) && !e->text.empty() &&
      !FindClassDecl(e->text, unit) && !t.names_class_type(e->text)) {
    diag.Error(e->range.start,
               "cannot cast class object handle to a non-class type",
               Subclause("8.4"));
  }

  if (!e->text.empty() && FindClassDecl(e->text, unit) != nullptr && e->lhs &&
      !IsClassVar(e->lhs, class_vars) &&
      (e->lhs->kind != ExprKind::kIdentifier || e->lhs->text != "null")) {
    diag.Error(e->range.start, "cannot cast non-class value to a class type",
               Subclause("8.4"));
  }
}

static bool ShareABaseClass(const HandleType& a, const HandleType& b,
                            const AncestryTables& tables) {
  const ClassChain kChain =
      ChainOf(FindClassDecl(a.name, tables.unit), a.args, tables);
  return !kChain.complete || HandleDerivesFrom(b, a.name, tables) ||
         std::ranges::any_of(kChain.classes, [&](const ClassDecl* c) {
           return HandleDerivesFrom(b, c->name, tables);
         });
}

static void CheckConditionalClassOperands(const Expr* e,
                                          const ClassHandleTables& t,
                                          DiagEngine& diag) {
  const std::optional<HandleType> kFirst = HandleNamed(e->true_expr, t);
  const std::optional<HandleType> kSecond = HandleNamed(e->false_expr, t);
  if (!kFirst || !kSecond || ShareABaseClass(*kFirst, *kSecond, t.Ancestry()))
    return;
  diag.Error(e->range.start,
             std::format("conditional operands of class types '{}' and '{}' "
                         "share no base class and neither is assignment "
                         "compatible with the other",
                         kFirst->name, kSecond->name),
             Subclause("11.4.11"));
}

static bool IsBareNewCall(const Expr* e) {
  return e && e->kind == ExprKind::kCall && e->text == "new";
}

static void CheckShallowCopySource(const Expr* e, const ClassHandleTables& t,
                                   DiagEngine& diag) {
  if (!IsBareNewCall(e) || e->lhs == nullptr) return;
  const Expr* src = e->lhs;
  if (src->kind != ExprKind::kIdentifier ||
      t.class_var_types.contains(src->text)) {
    return;
  }
  auto var = t.var_types.find(src->text);
  bool no_handle = var != t.var_types.end()
                       ? var->second != DataTypeKind::kNamed
                       : t.keyword_typed_params.contains(src->text);
  if (!no_handle) return;
  diag.Error(src->range.start,
             std::format("'{}' is no object handle, so 'new' makes no shallow "
                         "copy of it",
                         src->text),
             Subclause("A.2.4"));
}

static void CheckClassHandleExpr(const Expr* e, const ClassHandleTables& t,
                                 DiagEngine& diag) {
  if (!e) return;
  CheckShallowCopySource(e, t, diag);
  const auto& class_vars = t.class_vars;
  const auto& class_var_types = t.class_var_types;
  const CompilationUnit* unit = t.unit;

  if (e->kind == ExprKind::kBinary) CheckClassHandleBinary(e, t, diag);
  if (e->kind == ExprKind::kTernary) CheckConditionalClassOperands(e, t, diag);

  if (e->kind == ExprKind::kUnary &&
      IsHandleOperand(e->lhs, class_vars, class_var_types, unit)) {
    diag.Error(e->range.start,
               "operator is not allowed on class object handles",
               Subclause("8.4"));
  }

  if (e->kind == ExprKind::kPostfixUnary &&
      IsHandleOperand(e->lhs, class_vars, class_var_types, unit)) {
    diag.Error(e->range.start,
               "operator is not allowed on class object handles",
               Subclause("8.4"));
  }

  if (e->kind == ExprKind::kSelect && e->base &&
      IsClassVar(e->base, class_vars)) {
    diag.Error(e->range.start, "bit-select on class object handle is illegal",
               Subclause("8.4"));
  }

  if (e->kind == ExprKind::kCast) {
    CheckClassHandleCast(e, t, diag);
  }

  for (const Expr* child : {e->lhs, e->rhs, e->base, e->index, e->condition,
                            e->true_expr, e->false_expr})
    CheckClassHandleExpr(child, t, diag);
  for (const auto* elem : e->elements) CheckClassHandleExpr(elem, t, diag);
}

static const Expr* ExtractCallFromStmt(const Stmt* s) {
  const Expr* call = nullptr;
  if (s->kind == StmtKind::kExprStmt) {
    call = s->expr;
  } else if (s->kind == StmtKind::kBlockingAssign ||
             s->kind == StmtKind::kNonblockingAssign) {
    call = s->rhs;
  }
  if (call && call->kind == ExprKind::kCast) call = call->lhs;
  if (!call || call->kind != ExprKind::kCall) return nullptr;
  return call;
}

static void CheckInterfaceHandleRandConstraintMode(
    const Stmt* s,
    const std::unordered_map<std::string_view, std::string_view>& var_types,
    const CompilationUnit* unit, DiagEngine& diag) {
  const Expr* call = ExtractCallFromStmt(s);
  if (!call) return;
  const Expr* callee = call->lhs;
  if (!callee || callee->kind != ExprKind::kMemberAccess) return;
  if (!callee->lhs || callee->lhs->kind != ExprKind::kIdentifier) return;
  if (!callee->rhs || callee->rhs->kind != ExprKind::kIdentifier) return;
  auto method_name = callee->rhs->text;
  if (method_name != "rand_mode" && method_name != "constraint_mode") return;
  auto var_name = callee->lhs->text;
  auto it = var_types.find(var_name);
  if (it == var_types.end()) return;
  const auto* cls = FindClassDecl(it->second, unit);
  if (!cls || !cls->is_interface) return;
  diag.Error(callee->range.start,
             std::format("'{}' is not legal on interface class handle '{}'",
                         method_name, var_name),
             Subclause("8.26.9"));
}

static bool ClassHierarchyHasConstraint(const ClassDecl* cls,
                                        std::string_view constraint_name,
                                        const CompilationUnit* unit) {
  for (const auto* c = cls; c; c = FindBaseClass(c, unit)) {
    for (const auto* m : c->members) {
      if (m->kind == ClassMemberKind::kConstraint &&
          m->name == constraint_name) {
        return true;
      }
    }
  }
  return false;
}

static const Expr* MatchNamedConstraintModePrefix(const Stmt* s) {
  const Expr* call = ExtractCallFromStmt(s);
  if (!call) return nullptr;

  const Expr* callee = call->lhs;
  if (!callee || callee->kind != ExprKind::kMemberAccess) return nullptr;
  if (callee->rhs->text != "constraint_mode") return nullptr;

  const Expr* prefix = callee->lhs;
  if (prefix->kind != ExprKind::kMemberAccess) return nullptr;
  if (prefix->lhs->kind != ExprKind::kIdentifier) return nullptr;
  return prefix;
}

static void CheckNamedConstraintModeExists(
    const Stmt* s,
    const std::unordered_map<std::string_view, std::string_view>& var_types,
    const CompilationUnit* unit, DiagEngine& diag) {
  const Expr* prefix = MatchNamedConstraintModePrefix(s);
  if (!prefix) return;

  auto obj_name = prefix->lhs->text;
  auto constraint_name = prefix->rhs->text;

  auto it = var_types.find(obj_name);
  if (it == var_types.end()) return;
  const auto* cls = FindClassDecl(it->second, unit);
  if (!cls || cls->is_interface) return;

  if (ClassHierarchyHasConstraint(cls, constraint_name, unit)) return;

  diag.Error(prefix->rhs->range.start,
             std::format("constraint '{}' does not exist in the hierarchy of "
                         "class '{}'",
                         constraint_name, it->second),
             Subclause("18.9"));
}

static const Expr* MatchUnnamedModeCallWithoutArgument(
    const Stmt* s, std::string_view method,
    const std::unordered_map<std::string_view, std::string_view>& var_types,
    const CompilationUnit* unit) {
  const Expr* call = ExtractCallFromStmt(s);
  if (!call) return nullptr;
  const Expr* callee = call->lhs;
  if (!callee || callee->kind != ExprKind::kMemberAccess) return nullptr;
  if (callee->rhs->text != method) return nullptr;

  const Expr* recv = callee->lhs;
  if (recv->kind != ExprKind::kIdentifier) return nullptr;

  auto it = var_types.find(recv->text);
  if (it == var_types.end()) return nullptr;
  const auto* cls = FindClassDecl(it->second, unit);
  if (!cls || cls->is_interface) return nullptr;

  if (!call->args.empty()) return nullptr;
  return callee->rhs;
}

static void CheckUnnamedRandModeHasArgument(
    const Stmt* s,
    const std::unordered_map<std::string_view, std::string_view>& var_types,
    const CompilationUnit* unit, DiagEngine& diag) {
  const Expr* method =
      MatchUnnamedModeCallWithoutArgument(s, "rand_mode", var_types, unit);
  if (!method) return;
  diag.Error(method->range.start,
             "rand_mode() called with no variable name requires an on/off "
             "argument; the no-argument query form must name a random "
             "variable",
             Subclause("18.8"));
}

static void CheckUnnamedConstraintModeHasArgument(
    const Stmt* s,
    const std::unordered_map<std::string_view, std::string_view>& var_types,
    const CompilationUnit* unit, DiagEngine& diag) {
  const Expr* method = MatchUnnamedModeCallWithoutArgument(s, "constraint_mode",
                                                           var_types, unit);
  if (!method) return;
  diag.Error(method->range.start,
             "constraint_mode() called with no constraint name requires an "
             "on/off argument; the no-argument query form must name a "
             "constraint block",
             Subclause("18.9"));
}

static void ReportUnconstructibleClass(std::string_view name, SourceLoc loc,
                                       const CompilationUnit* unit,
                                       DiagEngine& diag) {
  const auto* cls = FindClassDecl(name, unit);
  if (cls == nullptr) return;
  if (cls->is_interface) {
    diag.Error(loc,
               std::format("cannot construct object of interface class '{}'",
                           cls->name),
               Subclause("8.26.5"));
  } else if (cls->is_virtual) {
    diag.Error(loc,
               std::format("cannot construct object of abstract class '{}'",
                           cls->name),
               Subclause("8.21"));
  }
}

static void CheckConstruction(std::string_view type, const Expr* init,
                              SourceLoc loc, const CompilationUnit* unit,
                              DiagEngine& diag) {
  if (!IsBareNewCall(init)) {
    ReportUnconstructibleClass(TypedConstructorScopeType(init), loc, unit,
                               diag);
    return;
  }
  const std::optional<StdPackageMember> kStd = StdPackageMemberNamed(type);
  if (kStd && !StdClassPrototype(*kStd).empty() &&
      !StdClassHasConstructor(*kStd)) {
    diag.Error(loc,
               std::format("cannot construct a {} object with 'new'", type),
               Subclause("9.7"));
    return;
  }
  ReportUnconstructibleClass(type, loc, unit, diag);
}

static std::string_view DeclaredHandleType(const DataType& type,
                                           const std::vector<Expr*>& dims) {
  return dims.empty() ? type.type_name : std::string_view();
}

static void CheckNewOnUnconstructibleHandle(
    const Stmt* s,
    const std::unordered_map<std::string_view, std::string_view>&
        class_var_types,
    const CompilationUnit* unit, DiagEngine& diag) {
  auto lt = class_var_types.find(ExprIdent(s->lhs));
  if (lt == class_var_types.end()) return;
  CheckConstruction(lt->second, s->rhs, s->range.start, unit, diag);
}

static bool ConstructsForTarget(
    const Expr* init, std::string_view target,
    const std::unordered_set<std::string_view>& class_names,
    const AncestryTables& tables) {
  const Expr* scope = TypedConstructorScope(init);
  if (scope == nullptr || !class_names.contains(scope->text)) return true;
  const std::vector<DataType> kArgs = SpecializationArguments(*scope);
  return HandleDerivesFrom(
      {scope->text, scope->has_param_spec ? &kArgs : nullptr}, target, tables);
}

static void ReportUnfitConstruction(SourceLoc loc, DiagEngine& diag) {
  diag.Error(loc,
             "typed constructor call type is not assignment compatible "
             "with the target",
             Subclause("8.8"));
}

static void CheckTypedConstructorCompatibility(
    const Stmt* s, const std::unordered_set<std::string_view>& class_names,
    const ClassHandleTables& t, DiagEngine& diag) {
  const std::optional<HandleType> kTarget = HandleNamed(s->lhs, t);
  if (kTarget &&
      !ConstructsForTarget(s->rhs, kTarget->name, class_names, t.Ancestry())) {
    ReportUnfitConstruction(s->range.start, diag);
  }
}

static void CheckClassHandleAssignCompatibility(const Stmt* s,
                                                const ClassHandleTables& t,
                                                DiagEngine& diag) {
  if (!(s->rhs && IsClassVar(s->rhs, t.class_vars))) return;
  if (!HandleFits(s->lhs, s->rhs, t)) {
    diag.Error(s->range.start,
               "class handle assignment requires assignment compatible types",
               Subclause("8.4"));
  }
}

static bool IsNonClassLiteral(const Expr* e) {
  return e->kind == ExprKind::kIntegerLiteral ||
         e->kind == ExprKind::kRealLiteral ||
         e->kind == ExprKind::kTimeLiteral ||
         e->kind == ExprKind::kStringLiteral ||
         e->kind == ExprKind::kUnbasedUnsizedLiteral;
}

static void CheckCompoundAssignOnClassHandle(const Stmt* s, DiagEngine& diag) {
  if (s->rhs && s->rhs->kind == ExprKind::kBinary &&
      IsCompoundAssignOp(s->rhs->op)) {
    diag.Error(s->range.start,
               "operator is not allowed on class object handles",
               Subclause("8.4"));
  }
}

static void CheckNonClassLiteralAssign(const Stmt* s, DiagEngine& diag) {
  if (IsNonClassLiteral(s->rhs)) {
    diag.Error(s->range.start,
               "cannot assign non-class value to class object handle",
               Subclause("8.4"));
  }
}

static void CheckClassHandleAssignTarget(
    const Stmt* s, const std::unordered_set<std::string_view>& class_names,
    const ClassHandleTables& t, DiagEngine& diag) {
  CheckCompoundAssignOnClassHandle(s, diag);
  CheckNewOnUnconstructibleHandle(s, t.class_var_types, t.unit, diag);
  CheckTypedConstructorCompatibility(s, class_names, t, diag);
  CheckClassHandleAssignCompatibility(s, t, diag);
  CheckNonClassLiteralAssign(s, diag);
}

bool ElaboratorClassRules::NamesClassType(std::string_view name) const {
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.type_name = name;
  const DataType& last = LastTypeInChain(
      LastTypeInChain(LastTypeInChain(named, local_typedefs_), item_typedefs_),
      typedefs_);
  if (last.kind != DataTypeKind::kNamed) return false;
  if (last.scope_name.empty()) return class_names_.contains(last.type_name);
  return class_names_.contains(std::string(last.scope_name) +
                               "::" + std::string(last.type_name));
}

void ElaboratorClassRules::RecordBlockTypedef(const Stmt& s) {
  if (s.kind == StmtKind::kBlockItemDecl &&
      s.decl_item->kind == ModuleItemKind::kTypedef) {
    local_typedefs_.insert_or_assign(s.decl_item->name,
                                     s.decl_item->typedef_type);
  }
}

void ElaboratorClassRules::WalkChildStmtsForClassHandleOps(const Stmt* s) {
  const auto kWalk = [this](Stmt* const& sub) {
    WalkStmtsForClassHandleOps(sub);
  };
  if (s->kind != StmtKind::kBlock && s->kind != StmtKind::kFork) {
    ForEachChildStmt(s, kWalk);
    return;
  }
  const auto kNames = class_var_names_;
  const auto kTypes = class_var_types_;
  const HandleArgs kArgs = class_var_args_;
  const TypedefMap kTypedefs = local_typedefs_;
  ForEachChildStmt(s, kWalk);
  class_var_names_ = kNames;
  class_var_types_ = kTypes;
  class_var_args_ = kArgs;
  local_typedefs_ = kTypedefs;
}

void ElaboratorClassRules::WalkStmtsForClassHandleOps(const Stmt* s) {
  if (!s) return;
  RecordBlockTypedef(*s);
  const ClassHandleTables kTables{
      class_var_names_,
      class_var_types_,
      class_var_args_,
      var_types_,
      keyword_typed_params_,
      unit_,
      typedefs_,
      std::bind_front(&ElaboratorClassRules::NamesClassType, this)};

  if (s->kind == StmtKind::kVarDecl &&
      s->var_decl_type.kind == DataTypeKind::kNamed &&
      class_names_.count(s->var_decl_type.type_name)) {
    if (s->var_unpacked_dims.empty()) class_var_names_.insert(s->var_name);
    class_var_types_[s->var_name] = s->var_decl_type.type_name;
    class_var_args_[s->var_name] = &s->var_decl_type.type_params;
    if (!ConstructsForTarget(s->var_init, s->var_decl_type.type_name,
                             class_names_, kTables.Ancestry())) {
      ReportUnfitConstruction(s->range.start, diag_);
    }
    CheckConstruction(
        DeclaredHandleType(s->var_decl_type, s->var_unpacked_dims), s->var_init,
        s->range.start, unit_, diag_);
    CheckShallowCopySource(s->var_init, kTables, diag_);
  }

  if ((s->kind == StmtKind::kBlockingAssign ||
       s->kind == StmtKind::kNonblockingAssign) &&
      IsClassVar(s->lhs, class_var_names_)) {
    CheckClassHandleAssignTarget(s, class_names_, kTables, diag_);
  }

  if ((s->kind == StmtKind::kBlockingAssign ||
       s->kind == StmtKind::kNonblockingAssign) &&
      s->lhs->kind == ExprKind::kIdentifier &&
      !IsClassVar(s->lhs, class_var_names_) &&
      IsClassVar(s->rhs, class_var_names_)) {
    diag_.Error(s->range.start,
                "cannot assign class object handle to a non-class variable",
                Subclause("8.4"));
  }

  CheckInterfaceHandleRandConstraintMode(s, class_var_types_, unit_, diag_);

  CheckNamedConstraintModeExists(s, class_var_types_, unit_, diag_);

  CheckUnnamedConstraintModeHasArgument(s, class_var_types_, unit_, diag_);

  CheckRandModeVariableNames(ExtractCallFromStmt(s), class_var_types_, unit_,
                             diag_);

  CheckUnnamedRandModeHasArgument(s, class_var_types_, unit_, diag_);

  CheckClassHandleExpr(s->rhs, kTables, diag_);
  CheckClassHandleExpr(s->expr, kTables, diag_);
  CheckClassHandleExpr(s->condition, kTables, diag_);
  WalkChildStmtsForClassHandleOps(s);
}

static std::unordered_set<std::string_view> KeywordTypedParams(
    const ModuleDecl& decl) {
  auto keyword = [](DataTypeKind k) {
    return k != DataTypeKind::kImplicit && k != DataTypeKind::kNamed &&
           k != DataTypeKind::kVoid;
  };
  std::unordered_set<std::string_view> names;
  for (size_t i = 0; i < decl.params.size(); ++i) {
    std::string_view name = decl.params[i].first;
    if (!decl.type_param_names.contains(name) &&
        keyword(decl.param_types[i].kind)) {
      names.insert(name);
    }
  }
  for (const ModuleItem* item : decl.items) {
    if (item->kind == ModuleItemKind::kParamDecl &&
        keyword(item->data_type.kind)) {
      names.insert(item->name);
    }
  }
  return names;
}

void ElaboratorClassRules::ValidateClassHandleOps(const ModuleDecl* decl) {
  if (class_names_.empty()) return;
  keyword_typed_params_ = KeywordTypedParams(*decl);
  item_typedefs_.clear();
  const ClassHandleTables kTables{
      class_var_names_,
      class_var_types_,
      class_var_args_,
      var_types_,
      keyword_typed_params_,
      unit_,
      typedefs_,
      std::bind_front(&ElaboratorClassRules::NamesClassType, this)};
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->init_expr &&
        item->data_type.kind == DataTypeKind::kNamed &&
        class_names_.count(item->data_type.type_name)) {
      if (!ConstructsForTarget(item->init_expr, item->data_type.type_name,
                               class_names_, kTables.Ancestry())) {
        ReportUnfitConstruction(item->loc, diag_);
      }
      CheckConstruction(
          DeclaredHandleType(item->data_type, item->unpacked_dims),
          item->init_expr, item->loc, unit_, diag_);
      CheckShallowCopySource(item->init_expr, kTables, diag_);
    }
    bool is_proc = IsProceduralItemKind(item->kind);
    if (is_proc && item->body) {
      WalkStmtsForClassHandleOps(item->body);
    }
  }
  WalkSubroutinesForClassHandleOps(decl->items);
}

void ElaboratorClassRules::ValidateClassHandleContAssign(
    const ModuleItem* item) {
  if (item->kind != ModuleItemKind::kContAssign) return;
  auto lhs_class = IsClassVar(item->assign_lhs, class_var_names_);
  auto rhs_class = IsClassVar(item->assign_rhs, class_var_names_);
  if (lhs_class || rhs_class) {
    diag_.Error(item->loc,
                "class object handle cannot be used in continuous assignment",
                Subclause("10.3"));
  }
}

}  // namespace delta
