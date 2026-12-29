#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

static const std::vector<Expr*> kNoUnpackedDims;

void BodyDeclScopes::DeclareFormal(const FunctionArg& arg) {
  decls_.push_back({.name = arg.name,
                    .type = &arg.data_type,
                    .unpacked_dims = &arg.unpacked_dims,
                    .constant = nullptr});
}

void BodyDeclScopes::DeclareVar(std::string_view name, const DataType* type,
                                const std::vector<Expr*>* unpacked_dims) {
  decls_.push_back({.name = name,
                    .type = type,
                    .unpacked_dims = unpacked_dims,
                    .constant = nullptr});
}

const BodyDeclScopes::Decl* BodyDeclScopes::Find(std::string_view name) const {
  for (auto it = decls_.rbegin(); it != decls_.rend(); ++it)
    if (it->name == name) return &*it;
  return nullptr;
}

BodyDeclScopes BodyDeclScopes::Without(std::string_view name) const {
  BodyDeclScopes others = *this;
  std::erase_if(others.decls_,
                [name](const Decl& decl) { return decl.name == name; });
  return others;
}

ScopeMap BodyDeclScopes::ConstantsWithin(const ScopeMap& outer) const {
  ScopeMap constants = outer;
  for (const Decl& decl : decls_) {
    std::optional<int64_t> value;
    if (decl.constant != nullptr)
      value = FoldParamHeldIn64Bits(decl.constant, *decl.type, constants);
    constants.erase(decl.name);
    if (value) constants.emplace(decl.name, *value);
  }
  return constants;
}

std::unordered_map<std::string_view, DataTypeKind>
BodyDeclScopes::VarKindsWithin(
    const std::unordered_map<std::string_view, DataTypeKind>& outer) const {
  std::unordered_map<std::string_view, DataTypeKind> kinds = outer;
  for (const Decl& decl : decls_) {
    kinds.erase(decl.name);
    if (decl.constant == nullptr) kinds.emplace(decl.name, decl.type->kind);
  }
  return kinds;
}

static bool DeclaresTypeName(const Stmt* s) {
  return s->kind == StmtKind::kBlockItemDecl &&
         (s->decl_item->kind == ModuleItemKind::kTypedef ||
          s->decl_item->kind == ModuleItemKind::kImportDecl);
}

static bool OpensScope(const Stmt* s) {
  return s->kind == StmtKind::kBlock || s->kind == StmtKind::kFork ||
         s->kind == StmtKind::kFor;
}

void BodyDeclScopes::Walk(const Stmt* s,
                          const std::function<void(const Stmt*)>& visit) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kVarDecl) {
    decls_.push_back({.name = s->var_name,
                      .type = &s->var_decl_type,
                      .unpacked_dims = &s->var_unpacked_dims,
                      .constant = s->var_is_param ? s->var_init : nullptr});
  }
  if (DeclaresTypeName(s)) type_decls_.push_back({s->decl_item, depth_});
  visit(s);
  size_t mark = decls_.size();
  size_t type_mark = type_decls_.size();
  if (s->kind == StmtKind::kFor) {
    for (size_t i = 0; i < s->for_inits.size(); ++i) {
      if (s->for_init_types[i].kind == DataTypeKind::kImplicit) continue;
      decls_.push_back({.name = ExprIdent(s->for_inits[i]->lhs),
                        .type = &s->for_init_types[i],
                        .unpacked_dims = &kNoUnpackedDims,
                        .constant = nullptr});
    }
  }
  const bool kOpensScope = OpensScope(s);
  if (kOpensScope) ++depth_;
  ForEachChildStmt(s, [&](Stmt* const& sub) { Walk(sub, visit); });
  if (!kOpensScope) return;
  --depth_;
  decls_.resize(mark);
  type_decls_.resize(type_mark);
}

}  // namespace delta
