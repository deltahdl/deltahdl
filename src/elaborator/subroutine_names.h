#pragma once

#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "elaborator/std_package.h"

namespace delta {

class DiagEngine;
struct ClassDecl;
struct ClassMember;
struct CompilationUnit;
struct DataType;
struct Expr;
struct ModuleItem;
struct PortDecl;
struct Stmt;

struct SubroutineNameScope {
  const CompilationUnit* unit = nullptr;
  std::vector<const std::vector<ModuleItem*>*> items{};
  const std::vector<PortDecl>* ports = nullptr;
  std::vector<const ClassDecl*> classes{};
  bool sees_unit = true;
};

SubroutineNameScope InMethodClass(SubroutineNameScope where,
                                  const ModuleItem& subroutine);

bool IsTaskDeclaration(const ModuleItem* subroutine);

struct NamedCallee {
  const ModuleItem* subroutine = nullptr;
  bool built_in_task = false;
};

class SubroutineNames {
 public:
  SubroutineNames(const SubroutineNameScope& scope,
                  const ModuleItem* subroutine);

  void AddLocals(const Stmt* s);

  bool EnablesTask(const Stmt* s) const;

  const ModuleItem* Called(const Expr& call) const;

 private:
  struct Receiver {
    const ClassDecl* cls = nullptr;
    std::optional<StdPackageMember> built_in{};
    const std::vector<ModuleItem*>* items = nullptr;
  };

  NamedCallee CallCallee(const Expr& call) const;
  NamedCallee CalleeOf(const Expr& target) const;
  NamedCallee BareCallee(std::string_view name) const;
  NamedCallee ScopedCallee(std::string_view scope, std::string_view name) const;
  NamedCallee ReceiverCallee(const Receiver& receiver,
                             std::string_view name) const;
  std::optional<NamedCallee> ClassCallee(const ClassDecl* cls,
                                         std::string_view name) const;
  Receiver ReceiverOf(const Expr& path) const;
  Receiver NamedReceiver(const Expr& path) const;
  Receiver MemberReceiver(const Receiver& outer, std::string_view name) const;
  Receiver ReceiverOfType(const DataType& written) const;
  const ClassDecl* OwnClass() const;
  const DataType* HandleType(std::string_view handle) const;
  const ClassMember* EnclosingMember(std::string_view name) const;
  const DataType* UnitVarType(std::string_view name) const;
  const DataType* ResolvedType(const DataType& type) const;
  const ClassDecl* ClassOfType(const DataType& type) const;
  const ClassMember* MemberOf(const ClassDecl* cls,
                              std::string_view name) const;
  const std::vector<ModuleItem*>* InstanceItems(std::string_view inst) const;

  const SubroutineNameScope& scope_;
  const CompilationUnit& unit_;
  std::unordered_map<std::string_view, const DataType*> locals_;
  std::vector<ModuleItem*> local_decls_;
};

void CheckFunctionStatements(const ModuleItem* func,
                             const SubroutineNameScope& where,
                             DiagEngine& diag);

}  // namespace delta
