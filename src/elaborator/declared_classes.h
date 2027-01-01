#pragma once

#include <unordered_map>

#include "common/source_loc.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/value_scopes.h"

namespace delta {

struct ClassDecl;
struct CompilationUnit;
struct DataType;
struct Expr;

class ClassScopeWalk : public ScopedWalk {
 public:
  using ScopedWalk::ScopedWalk;
  using ScopedWalk::Scopes;

  const NameScope& MembersOf(const ClassDecl& cls) const {
    return *members_.at(&cls);
  }

 private:
  void VisitExpr(const Expr&, const NameScope&) override {}

  void VisitType(const DataType&, SourceLoc, const NameScope&) override {}

  void VisitClass(const ClassDecl& cls, const NameScope& scope) override {
    members_.emplace(&cls, &scope);
  }

  std::unordered_map<const ClassDecl*, const NameScope*> members_;
};

bool IsSetOnceElaborated(const ScopedValue& type);

class DeclaredClasses {
 public:
  explicit DeclaredClasses(const CompilationUnit& among) : among_(among) {}

  ScopedValue TypeIn(const ClassDecl& cls, const DataType& type) const;

  bool MayDeriveFrom(const ClassDecl& cls, const ScopedValue& base) const;

 private:
  const ClassScopeWalk& UnitOf(const ClassDecl& cls) const;

  const CompilationUnit& among_;
  mutable std::unordered_map<const CompilationUnit*, ClassScopeWalk> units_;
};

}  // namespace delta
