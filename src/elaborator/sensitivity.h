#pragma once

#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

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
  std::unordered_map<std::string_view, std::unordered_set<std::string_view>>
      class_names;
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

std::string_view EnclosingScope(std::string_view scope);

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
};

void AddScopedCallFunctions(const Stmt* body, const ScopedCallSite& site,
                            Arena& arena, InferenceFuncs& calls);

}  // namespace delta
