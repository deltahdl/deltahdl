#pragma once

#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_type.h"

namespace delta {

struct ClassDecl;
struct CompilationUnit;
struct Expr;

struct SpecializationSite {
  SourceLoc loc;
  const NameScope& scope;
  const NameScope& values;
};

DataType TypeNamed(std::string_view scope_name, std::string_view name);

NameScope HeaderScopeOf(const ClassDecl& cls, const NameScope& scope);

class ClassSpecializationWalk : public ScopedWalk {
 public:
  explicit ClassSpecializationWalk(const CompilationUnit& unit)
      : ScopedWalk(unit) {}

 protected:
  virtual void VisitSpecialization(const ClassDecl& cls,
                                   const std::vector<DataType>& assignments,
                                   const SpecializationSite& site) = 0;

  void VisitExpr(const Expr& e, const NameScope& scope) override;

  void VisitType(const DataType& type, SourceLoc loc,
                 const NameScope& scope) override;

  void VisitClass(const ClassDecl& cls, const NameScope& scope) override;

  const ClassDecl* BaseOf(const ClassDecl& cls, const NameScope& scope) const;

 private:
  void Enter(const DataType& named, const std::vector<DataType>& assignments,
             const SpecializationSite& site);

  void EnterNamed(std::string_view scope_name, std::string_view name,
                  const std::vector<DataType>& assignments,
                  const SpecializationSite& site);
};

}  // namespace delta
