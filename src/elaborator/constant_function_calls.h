#pragma once

#include <unordered_map>

#include "elaborator/value_scopes.h"

namespace delta {

struct Expr;
struct ModuleItem;
struct Stmt;

class ConstantFunctionCalls {
 public:
  explicit ConstantFunctionCalls(ValueScopes& scopes) : scopes_(scopes) {}

  bool CallsNonConstantFunction(const Expr* e, const NameScope& scope);

 private:
  bool IsConstant(const ValueSymbol& function);

  bool MeetsTheRules(const ModuleItem& function, const NameScope& where);

  void DeclareLocals(Stmt* stmt, NameScope& locals);

  bool StatementReadsOutside(const Stmt* stmt, const NameScope& locals);

  bool ReadsOutside(const Expr* e, const NameScope& locals);

  bool CallReadsOutside(const Expr& call, const NameScope& locals);

  bool WithReadsOutside(const Expr& call, const NameScope& locals);

  bool IsNamedThroughTheHierarchy(const Expr& access,
                                  const NameScope& locals) const;

  ValueScopes& scopes_;
  std::unordered_map<const ModuleItem*, bool> judged_;
};

}  // namespace delta
