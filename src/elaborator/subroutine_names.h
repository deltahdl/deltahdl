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

// The scope a statement or an expression is written in, as far as finding
// the subroutine a name in it refers to.
struct SubroutineNameScope {
  const CompilationUnit* unit = nullptr;
  // The item lists enclosing the code, innermost first: generate block
  // bodies, then the design element's, the package's or the unit's items.
  std::vector<const std::vector<ModuleItem*>*> items{};
  const std::vector<PortDecl>* ports = nullptr;
  // The classes enclosing the code, innermost first: the class of its method,
  // then each class that class is nested in.
  std::vector<const ClassDecl*> classes{};
  // A package cannot refer to the compilation unit's items (§26.2).
  bool sees_unit = true;
};

// The scope a subroutine's body sees: for a method whose body is written
// outside its class, its class's members come first.
SubroutineNameScope InMethodClass(SubroutineNameScope where,
                                  const ModuleItem& subroutine);

// Whether a declared subroutine is a task, a DPI import's included.
bool IsTaskDeclaration(const ModuleItem* subroutine);

// What a name of a subroutine refers to: a declared subroutine, or a method
// of a built-in class of the std package, which has no declaration.
struct NamedCallee {
  const ModuleItem* subroutine = nullptr;
  bool built_in_task = false;
};

// Finds the subroutine a call names, whichever way the call names it: a bare
// name, a package, class or $unit scope, this or super, a class handle or a
// property reached through one, a virtual interface, an instance or an
// interface port.
class SubroutineNames {
 public:
  // The formals and locals of `subroutine`, when one is given, are names a
  // handle may be; code outside a subroutine adds its locals with AddLocals.
  SubroutineNames(const SubroutineNameScope& scope,
                  const ModuleItem* subroutine);

  void AddLocals(const Stmt* s);

  bool EnablesTask(const Stmt* s) const;

  // The declared subroutine a call names, or nothing when it names a built-in
  // method or nothing declared.
  const ModuleItem* Called(const Expr& call) const;

 private:
  // What a name before a dot refers to: an object of a user class or of a
  // built-in class of the std package, or the items of an instance or an
  // interface.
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
  Receiver NamedReceiver(std::string_view name) const;
  Receiver MemberReceiver(const Receiver& outer, std::string_view name) const;
  Receiver ReceiverOfType(const DataType& written) const;
  const ClassDecl* OwnClass() const;
  const DataType* HandleType(std::string_view handle) const;
  const ClassMember* EnclosingMember(std::string_view name) const;
  const DataType* ResolvedType(const DataType& type) const;
  const ModuleItem* TypedefNamed(const DataType& type) const;
  const ClassDecl* ClassOfType(const DataType& type) const;
  const ClassMember* MemberOf(const ClassDecl* cls,
                              std::string_view name) const;
  const std::vector<ModuleItem*>* InstanceItems(std::string_view inst) const;

  const SubroutineNameScope& scope_;
  const CompilationUnit& unit_;
  std::unordered_map<std::string_view, const DataType*> locals_;
};

// Reports what a function's statements may not hold: a statement that can
// block or a task enable (§13.4), a value returned from a void function or an
// object named like the function (§13.4.1), and a value returned from a
// constructor (§8.7).
void CheckFunctionStatements(const ModuleItem* func,
                             const SubroutineNameScope& where,
                             DiagEngine& diag);

}  // namespace delta
