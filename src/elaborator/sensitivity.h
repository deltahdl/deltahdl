#pragma once

#include <cstddef>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "elaborator/const_eval.h"

namespace delta {

struct Expr;
struct Stmt;
struct EventExpr;
struct ModuleItem;
struct ModuleDecl;
struct CompilationUnit;
class Arena;

using FuncMap = std::unordered_map<std::string_view, const ModuleItem*>;

struct InferenceFuncs {
  FuncMap funcs;
  FuncMap entered;
  std::unordered_map<std::string, std::string> imported;
  std::unordered_map<std::string_view, std::unordered_set<std::string_view>>
      class_names;
  std::size_t block_depth = 0;
  std::function<std::optional<std::string>(std::size_t depth,
                                           std::string_view name)>
      prefix_declaring;
  std::function<ScopeMap(std::size_t depth)> constants_at;
};

void CollectExprReads(const Expr* expr, std::unordered_set<std::string>& out);

void CollectExprReadsAndMethodObjects(const Expr* expr,
                                      std::unordered_set<std::string>& names,
                                      std::unordered_set<std::string>& objects);

std::string ListedName(const Expr& id);

bool DottedNamePath(const Expr* expr, std::string& out);

std::string IteratorOfWithClause(const Expr* host);

void ForEachStmtReadExpr(const Stmt* stmt,
                         const std::function<void(const Expr*)>& fn);

void CollectStmtReads(const Stmt* stmt, std::unordered_set<std::string>& out);

void CollectWrittenNames(const Stmt* stmt,
                         std::unordered_set<std::string>& out);

void CollectBlockLocalNames(const Stmt* stmt,
                            std::unordered_set<std::string>& out);

std::optional<std::size_t> BlockDepth(std::string_view scope);

std::string BlockScopeMark(std::size_t depth);

std::string EnclosingScope(std::string_view scope);

std::string NameSeenFrom(std::string_view scope, const InferenceFuncs& calls,
                         std::string_view name);

void ForEachCalledFunction(
    const Stmt* body, const InferenceFuncs& calls,
    const std::function<void(std::string_view, const ModuleItem&)>& fn);

std::vector<EventExpr> InferSensitivity(
    const Stmt* body, Arena& arena, const InferenceFuncs* calls = nullptr,
    bool exclude_written = true,
    const std::unordered_set<std::string_view>* const_names = nullptr);

struct ScopedCallSite {
  const std::vector<const ModuleDecl*>& decl_path;
  const CompilationUnit& unit;
  const std::function<const ModuleDecl*(std::string_view)>& find_module;
  const std::vector<const std::vector<ModuleItem*>*>& blocks;
  const std::function<std::string_view(const std::vector<ModuleItem*>&,
                                       std::string_view)>& import_origin;
};

void AddScopedCallFunctions(const Stmt* body, const ScopedCallSite& site,
                            Arena& arena, InferenceFuncs& calls);

}  // namespace delta
