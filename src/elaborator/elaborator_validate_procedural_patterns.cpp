#include <cstddef>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/elaborator_validate_operations.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

void ElaboratorOperationRules::CheckStatementArrayPattern(
    const Stmt& s, const BodyDeclScopes& decls) {
  const bool kAssigns = s.kind == StmtKind::kBlockingAssign ||
                        s.kind == StmtKind::kNonblockingAssign;
  const bool kDeclares = s.kind == StmtKind::kVarDecl && s.var_init != nullptr;
  if (!kAssigns && !kDeclares) return;
  const Expr* value = kAssigns ? s.rhs : s.var_init;
  if (value->kind != ExprKind::kAssignmentPattern) return;
  const ScopeMap kConstants =
      decls.ConstantsWithin(replicate_multiplier_scope_);
  const ArrayPatternCheck kCheck{typedefs_,
                                 aggregate_typedef_names_,
                                 var_types_,
                                 {kConstants, kConstants},
                                 diag_};
  if (kDeclares) {
    kCheck.Check(value, s.var_decl_type, s.var_unpacked_dims,
                 value->range.start);
    return;
  }
  if (s.lhs->kind != ExprKind::kIdentifier || decls.Find(s.lhs->text)) return;
  auto it = pattern_target_arrays_.find(s.lhs->text);
  if (it == pattern_target_arrays_.end()) return;
  kCheck.Check(value, it->second->data_type, it->second->unpacked_dims,
               value->range.start);
}

void ElaboratorOperationRules::CheckProceduralArrayPatterns(
    const std::vector<FunctionArg>& formals, const std::vector<Stmt*>& body) {
  BodyDeclScopes decls(false);
  for (const auto& arg : formals) decls.DeclareFormal(arg);
  for (const Stmt* s : body) {
    decls.Walk(s,
               [&](const Stmt* st) { CheckStatementArrayPattern(*st, decls); });
  }
}

namespace {
struct TypedPatternScope {
  const ArrayPatternCheck& check;
  const TypedefMap& typedefs;
  const std::unordered_map<std::string_view, std::vector<Expr*>>& td_array_dims;
  const std::unordered_map<std::string_view, const ModuleItem*>& module_vars;
  const BodyDeclScopes* body;
};

struct PrefixArrayType {
  const DataType* elem;
  std::vector<Expr*> unpacked_dims;
};
}  // namespace

static std::optional<PrefixArrayType> TypedefPrefixType(
    std::string_view name, const TypedPatternScope& scope) {
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.type_name = name;
  std::vector<std::string_view> chain;
  if (FollowTypedefs(named, scope.typedefs, chain) == nullptr)
    return std::nullopt;
  for (std::string_view link : chain) {
    auto dims = scope.td_array_dims.find(link);
    if (dims != scope.td_array_dims.end())
      return PrefixArrayType{&scope.typedefs.find(link)->second, dims->second};
  }
  return PrefixArrayType{&scope.typedefs.find(name)->second, {}};
}

namespace {
struct BodyTypeMatch {
  const ModuleItem* local_typedef = nullptr;
  size_t at = 0;
  std::string imported_key;
};

using TypeDeclList = std::vector<BodyDeclScopes::TypeDecl>;
}  // namespace

static bool DeclaresLocally(const ModuleItem* item, std::string_view name) {
  if (item->kind == ModuleItemKind::kTypedef) return item->name == name;
  return !item->import_item.is_wildcard && item->import_item.item_name == name;
}

static BodyTypeMatch LocalMatch(const ModuleItem* item, size_t at) {
  if (item->kind == ModuleItemKind::kTypedef)
    return BodyTypeMatch{item, at, {}};
  return BodyTypeMatch{nullptr, at,
                       std::format("{}::{}", item->import_item.package_name,
                                   item->import_item.item_name)};
}

static std::optional<BodyTypeMatch> MatchInScope(const TypeDeclList& decls,
                                                 size_t first, size_t end,
                                                 std::string_view name,
                                                 const TypedefMap& typedefs) {
  for (size_t i = end; i > first; --i) {
    if (DeclaresLocally(decls[i - 1].item, name))
      return LocalMatch(decls[i - 1].item, i - 1);
  }
  for (size_t i = first; i < end; ++i) {
    const ModuleItem* item = decls[i].item;
    if (item->kind != ModuleItemKind::kImportDecl ||
        !item->import_item.is_wildcard)
      continue;
    std::string key =
        std::format("{}::{}", item->import_item.package_name, name);
    if (typedefs.contains(key))
      return BodyTypeMatch{nullptr, i, std::move(key)};
  }
  return std::nullopt;
}

static std::optional<BodyTypeMatch> FindBodyType(std::string_view name,
                                                 size_t end,
                                                 const TypeDeclList& decls,
                                                 const TypedefMap& typedefs) {
  while (end > 0) {
    size_t first = end - 1;
    while (first > 0 && decls[first - 1].depth == decls[end - 1].depth) --first;
    if (auto match = MatchInScope(decls, first, end, name, typedefs))
      return match;
    end = first;
  }
  return std::nullopt;
}

static std::optional<PrefixArrayType> BodyPrefixType(
    std::string_view name, size_t end, const TypedPatternScope& scope);

static std::optional<PrefixArrayType> LocalTypedefType(
    const ModuleItem* td, size_t at, const TypedPatternScope& scope) {
  const DataType& type = td->typedef_type;
  if (type.kind != DataTypeKind::kNamed || type.packed_dim_left != nullptr)
    return PrefixArrayType{&type, td->unpacked_dims};
  std::optional<PrefixArrayType> named =
      type.scope_name.empty()
          ? BodyPrefixType(type.type_name, at, scope)
          : TypedefPrefixType(
                std::format("{}::{}", type.scope_name, type.type_name), scope);
  return named.transform([td](PrefixArrayType inner) {
    inner.unpacked_dims.insert(inner.unpacked_dims.begin(),
                               td->unpacked_dims.begin(),
                               td->unpacked_dims.end());
    return inner;
  });
}

static std::optional<PrefixArrayType> BodyPrefixType(
    std::string_view name, size_t end, const TypedPatternScope& scope) {
  std::optional<BodyTypeMatch> match =
      FindBodyType(name, end, scope.body->TypeDecls(), scope.typedefs);
  if (!match.has_value()) return TypedefPrefixType(name, scope);
  if (match->local_typedef != nullptr)
    return LocalTypedefType(match->local_typedef, match->at, scope);
  return TypedefPrefixType(match->imported_key, scope);
}

static std::optional<PrefixArrayType> NamedPrefixType(
    std::string_view name, const TypedPatternScope& scope) {
  if (scope.body == nullptr) return TypedefPrefixType(name, scope);
  return BodyPrefixType(name, scope.body->TypeDecls().size(), scope);
}

static std::optional<PrefixArrayType> TypeRefExprType(
    const Expr* ref, const TypedPatternScope& scope) {
  std::string_view name = ExprIdent(ref->lhs);
  if (scope.body != nullptr) {
    if (const BodyDeclScopes::Decl* decl = scope.body->Find(name))
      return PrefixArrayType{decl->type, *decl->unpacked_dims};
  }
  auto it = scope.module_vars.find(name);
  if (it == scope.module_vars.end()) return std::nullopt;
  return PrefixArrayType{&it->second->data_type, it->second->unpacked_dims};
}

static std::string ScopedTypedefKey(const Expr* scoped) {
  return std::string(ExprIdent(scoped->lhs)) +
         "::" + std::string(ExprIdent(scoped->rhs));
}

static std::optional<PrefixArrayType> TypeValuePrefixType(
    const DataType* written, const TypedPatternScope& scope) {
  if (written->kind == DataTypeKind::kNamed &&
      written->packed_dim_left == nullptr && written->scope_name.empty())
    return NamedPrefixType(written->type_name, scope);
  return PrefixArrayType{written, {}};
}

static std::optional<PrefixArrayType> PrefixType(
    const Expr* cast, const TypedPatternScope& scope) {
  const Expr* ref = cast->rhs;
  if (ref == nullptr) return NamedPrefixType(cast->text, scope);
  if (ref->kind != ExprKind::kTypeRef)
    return TypedefPrefixType(ScopedTypedefKey(ref), scope);
  if (ref->type_value != nullptr)
    return TypeValuePrefixType(ref->type_value, scope);
  if (ref->lhs->is_scope_resolution)
    return TypedefPrefixType(ScopedTypedefKey(ref->lhs), scope);
  return TypeRefExprType(ref, scope);
}

static void CheckTypedPattern(const Expr& cast, const PrefixArrayType& type,
                              const TypedPatternScope& scope) {
  const ArrayPatternCheck& outer = scope.check;
  const ScopeMap kConstants =
      scope.body == nullptr
          ? outer.constants.of_value
          : scope.body->ConstantsWithin(outer.constants.of_value);
  ArrayPatternCheck{outer.typedefs,
                    outer.aggregate_typedefs,
                    outer.var_types,
                    {kConstants, kConstants},
                    outer.diag}
      .Check(cast.lhs, *type.elem, type.unpacked_dims, cast.range.start);
}

static void CheckTypedArrayPatternsIn(const Expr* e,
                                      const TypedPatternScope& scope) {
  if (e == nullptr) return;
  if (e->kind == ExprKind::kCast &&
      e->lhs->kind == ExprKind::kAssignmentPattern) {
    if (auto type = PrefixType(e, scope)) CheckTypedPattern(*e, *type, scope);
  }
  ForEachExprChild(e, [&scope](const Expr* child) {
    CheckTypedArrayPatternsIn(child, scope);
  });
}

static void CheckProceduralTypedArrayPatterns(
    const std::vector<FunctionArg>& formals, const std::vector<Stmt*>& body,
    TypedPatternScope scope) {
  BodyDeclScopes decls(false);
  for (const auto& arg : formals) decls.DeclareFormal(arg);
  scope.body = &decls;
  for (const Stmt* s : body) {
    decls.Walk(s, [&scope](const Stmt* st) {
      ForEachChildExpr(
          st, [&scope](const Expr* e) { CheckTypedArrayPatternsIn(e, scope); });
    });
  }
}

static void CheckItemTypedArrayPatterns(const ModuleItem* item,
                                        const TypedPatternScope& scope) {
  CheckTypedArrayPatternsIn(item->init_expr, scope);
  CheckTypedArrayPatternsIn(item->assign_lhs, scope);
  CheckTypedArrayPatternsIn(item->assign_rhs, scope);
  for (const auto& conn : item->inst_ports)
    CheckTypedArrayPatternsIn(conn.second, scope);
  if (IsProceduralItemKind(item->kind))
    CheckProceduralTypedArrayPatterns({}, {item->body}, scope);
  CheckProceduralTypedArrayPatterns(item->func_args, item->func_body_stmts,
                                    scope);
}

using StructTargetTypes = std::unordered_map<std::string_view, const DataType*>;

namespace {
struct StructPatternScope {
  const StructTargetTypes& module_types;
  const TypedefMap& typedefs;
  const ScopeMap& constants;
  DiagEngine& diag;
};
}  // namespace

static const DataType* WholeTargetType(const Expr* lhs,
                                       const BodyDeclScopes& scopes,
                                       const StructTargetTypes& module_types) {
  if (lhs->kind != ExprKind::kIdentifier) return nullptr;
  if (const BodyDeclScopes::Decl* decl = scopes.Find(lhs->text))
    return decl->unpacked_dims->empty() ? decl->type : nullptr;
  auto it = module_types.find(lhs->text);
  return it == module_types.end() ? nullptr : it->second;
}

static void CheckBodyStructPattern(const Expr* value, const DataType* type,
                                   const BodyDeclScopes& decls,
                                   const StructPatternScope& scope) {
  if (value->kind != ExprKind::kAssignmentPattern &&
      value->kind != ExprKind::kCast)
    return;
  const ScopeMap kConstants = decls.ConstantsWithin(scope.constants);
  CheckStructOrUnionPatternFor(value, type,
                               {scope.typedefs,
                                {kConstants, kConstants},
                                value->range.start,
                                scope.diag});
}

static void CheckProceduralStructPatterns(
    const std::vector<FunctionArg>& formals, const std::vector<Stmt*>& body,
    const StructPatternScope& scope) {
  BodyDeclScopes scopes(false);
  for (const auto& arg : formals) scopes.DeclareFormal(arg);
  for (const Stmt* s : body) {
    scopes.Walk(s, [&](const Stmt* st) {
      if (st->kind == StmtKind::kVarDecl && st->var_init != nullptr &&
          st->var_unpacked_dims.empty()) {
        CheckBodyStructPattern(st->var_init, &st->var_decl_type, scopes, scope);
      }
      if (st->kind != StmtKind::kBlockingAssign &&
          st->kind != StmtKind::kNonblockingAssign)
        return;
      CheckBodyStructPattern(
          st->rhs, WholeTargetType(st->lhs, scopes, scope.module_types), scopes,
          scope);
    });
  }
}

static void CheckItemStructPatterns(const ModuleItem* item,
                                    const StructPatternScope& scope) {
  if (IsProceduralItemKind(item->kind))
    CheckProceduralStructPatterns({}, {item->body}, scope);
  CheckProceduralStructPatterns(item->func_args, item->func_body_stmts, scope);
  if (item->kind != ModuleItemKind::kContAssign) return;
  const BodyDeclScopes kNoLocals(false);
  CheckBodyStructPattern(
      item->assign_rhs,
      WholeTargetType(item->assign_lhs, kNoLocals, scope.module_types),
      kNoLocals, scope);
}

void ElaboratorOperationRules::CheckContinuousArrayPattern(
    const ModuleItem* item) {
  const ArrayPatternCheck kCheck{
      typedefs_,
      aggregate_typedef_names_,
      var_types_,
      {replicate_multiplier_scope_, replicate_multiplier_scope_},
      diag_};
  if (item->kind == ModuleItemKind::kNetDecl && item->init_expr != nullptr) {
    kCheck.Check(item->init_expr, item->data_type, item->unpacked_dims,
                 item->init_expr->range.start);
  }
  if (item->kind != ModuleItemKind::kContAssign ||
      item->assign_lhs->kind != ExprKind::kIdentifier)
    return;
  auto it = pattern_target_arrays_.find(item->assign_lhs->text);
  if (it == pattern_target_arrays_.end()) return;
  kCheck.Check(item->assign_rhs, it->second->data_type,
               it->second->unpacked_dims, item->assign_rhs->range.start);
}

void ElaboratorOperationRules::ValidateProceduralArrayPatterns(
    const ModuleDecl* decl) {
  pattern_target_arrays_.clear();
  StructTargetTypes struct_targets;
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kNetDecl)
      pattern_target_arrays_[item->name] = item;
    if (item->kind != ModuleItemKind::kVarDecl) continue;
    pattern_target_arrays_[item->name] = item;
    if (item->unpacked_dims.empty())
      struct_targets[item->name] = &item->data_type;
  }
  const ArrayPatternCheck kCheck{
      typedefs_,
      aggregate_typedef_names_,
      var_types_,
      {replicate_multiplier_scope_, replicate_multiplier_scope_},
      diag_};
  const TypedPatternScope kTypedScope{kCheck, typedefs_, td_array_dims_,
                                      pattern_target_arrays_, nullptr};
  for (const auto& param : decl->params)
    CheckTypedArrayPatternsIn(param.second, kTypedScope);
  for (const auto* item : decl->items) {
    CheckContinuousArrayPattern(item);
    CheckItemTypedArrayPatterns(item, kTypedScope);
    if (IsProceduralItemKind(item->kind))
      CheckProceduralArrayPatterns({}, {item->body});
    CheckItemStructPatterns(
        item, {struct_targets, typedefs_, replicate_multiplier_scope_, diag_});
    CheckProceduralArrayPatterns(item->func_args, item->func_body_stmts);
  }
}

}  // namespace delta
