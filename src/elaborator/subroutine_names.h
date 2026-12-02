#pragma once

#include <cstdint>
#include <deque>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "elaborator/std_package.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_type.h"

namespace delta {

class DiagEngine;
struct ClassDecl;
struct ClassMember;
struct CompilationUnit;
struct Expr;
struct ModuleDecl;
struct ModuleItem;
struct PortDecl;
struct Stmt;

using TypeActuals = std::unordered_map<std::string_view, DataType>;

struct InstanceScope {
  const ModuleDecl* element = nullptr;
  std::vector<const std::vector<ModuleItem*>*> scopes{};
};

struct SubroutineNameScope {
  const CompilationUnit* unit = nullptr;
  std::vector<const std::vector<ModuleItem*>*> items{};
  const std::vector<PortDecl>* ports = nullptr;
  std::vector<const ClassDecl*> classes{};
  bool sees_unit = true;
  std::vector<InstanceScope> instance_path{};
  const TypeActuals* type_actuals = nullptr;
  const ClassDecl* type_actuals_class = nullptr;
};

SubroutineNameScope InMethodClass(SubroutineNameScope where,
                                  const ModuleItem& subroutine);

SubroutineNameScope ScopeDeclaring(const ClassDecl& cls,
                                   const CompilationUnit& unit);

bool IsTaskDeclaration(const ModuleItem* subroutine);

enum class ModuleItemKind : std::uint8_t;

bool IsGenerateConstruct(ModuleItemKind kind);

struct NamedCallee {
  const ModuleItem* subroutine = nullptr;
  const StdMethodPrototype* prototype = nullptr;
  const TypeSite* site = nullptr;
  const TypeActuals* bindings = nullptr;
};

class SubroutineNames {
 public:
  SubroutineNames(const SubroutineNameScope& scope,
                  const ModuleItem* subroutine);
  SubroutineNames(const SubroutineNames&) = delete;
  SubroutineNames& operator=(const SubroutineNames&) = delete;

  void AddLocals(const Stmt* s);

  bool EnablesTask(const Stmt* s) const;

  NamedCallee Callee(const Expr& call) const;

 private:
  using Items = std::vector<ModuleItem*>;

  struct Receiver {
    const ClassDecl* cls = nullptr;
    std::optional<StdPackageMember> built_in{};
    const Items* items = nullptr;
    const TypeSite* site = nullptr;
    const DataType* aggregate = nullptr;
    const TypeActuals* bindings = nullptr;
    bool std_package = false;
    bool coverage = false;
  };

  struct Declared {
    const DataType* type = nullptr;
    const TypeSite* site = nullptr;
    bool coverage = false;
    const TypeActuals* bindings = nullptr;
  };

  struct FoundMember {
    const ClassMember* member = nullptr;
    const ClassDecl* owner = nullptr;
    const TypeActuals* bindings = nullptr;
  };

  void OpenSites();
  NamedCallee CalleeOf(const Expr& target) const;
  NamedCallee BareCallee(std::string_view name) const;
  std::optional<NamedCallee> LocalCallee(std::string_view name) const;
  NamedCallee ScopeCallee(const Items& items, const TypeSite* site,
                          std::string_view name) const;
  NamedCallee ImportedCallee(const Items& items, std::string_view name) const;
  NamedCallee UpwardCallee(std::string_view name) const;
  NamedCallee ReceiverCallee(const Receiver& receiver,
                             std::string_view name) const;
  std::optional<NamedCallee> ClassCallee(const Receiver& at,
                                         std::string_view name) const;
  Receiver ReceiverOf(const Expr& path) const;
  Receiver ChoiceReceiver(const Expr& choice) const;
  Receiver CastReceiver(const Expr& cast) const;
  Receiver CallReceiver(const Expr& call) const;
  Receiver NamedReceiver(const Expr& path) const;
  Receiver ScopeReceiver(std::string_view name) const;
  Receiver UpwardScope(std::string_view name) const;
  Receiver ScopeAmong(const Items& items, const TypeSite* site,
                      std::string_view name) const;
  Receiver ScopeOf(const Expr& prefix) const;
  Receiver NamedScope(const Expr& prefix) const;
  Receiver ScopeMember(const Receiver& outer, std::string_view name) const;
  Receiver ClassScopeMember(const ClassDecl* cls, std::string_view name) const;
  Receiver PackageReceiver(std::string_view name) const;
  Receiver ElementReceiver(std::string_view name) const;
  Receiver MemberReceiver(const Receiver& outer, std::string_view name) const;
  Receiver ClassMemberReceiver(const Receiver& outer,
                               std::string_view name) const;
  Receiver AggregateMember(const Receiver& outer, std::string_view name) const;
  Receiver ReceiverOfType(const DataType& written, const TypeSite* site,
                          const TypeActuals* bound = nullptr) const;
  Receiver NamedTypeReceiver(const DataType& type, const TypeSite& site) const;
  SitedType Resolved(const DataType& written, const TypeSite& site,
                     const TypeActuals* bound) const;
  const TypeActuals* BindingsOf(const ClassDecl& cls,
                                const std::vector<DataType>& args,
                                const TypeSite& site) const;
  const TypeActuals* AttachedActuals(const ClassDecl* cls) const;
  Receiver BaseOf(const ClassDecl& cls, const TypeActuals* bindings) const;
  const DataType& Made(DataType type) const;
  const ClassDecl* OwnClass() const;
  Declared HandleType(std::string_view handle) const;
  Declared EnclosingMember(std::string_view name) const;
  Declared UnitVar(std::string_view name) const;
  const ClassDecl* ClassOfType(const DataType& type,
                               const TypeSite& site) const;
  const ClassDecl* ClassNamed(std::string_view name,
                              const TypeSite& site) const;
  FoundMember MemberOf(Receiver at, std::string_view name) const;
  const TypeSite* ClassSite(const ClassDecl* cls) const;
  const TypeSite* DeclaringSite(const ClassDecl* cls) const;
  const TypeSite* TypedefSites(const ClassDecl* cls,
                               const TypeSite* outer) const;
  std::vector<const TypeSite*> ChainOf(const std::vector<const Items*>& scopes,
                                       SiteKind outermost,
                                       const TypeActuals* actuals) const;
  const TypeSite* NewSite(const TypeSite& site) const;

  const SubroutineNameScope& scope_;
  const CompilationUnit& unit_;
  std::unordered_map<std::string_view, const DataType*> locals_;
  Items local_decls_;
  Items no_items_;
  mutable std::deque<TypeSite> sites_;
  mutable std::deque<Items> typedef_lists_;
  mutable std::deque<DataType> made_types_;
  mutable std::deque<TypeActuals> bindings_;
  const TypeSite* unit_site_ = nullptr;
  std::vector<const TypeSite*> item_sites_;
  std::vector<const TypeSite*> class_sites_;
  TypeSite* locals_site_ = nullptr;
};

void CheckFunctionStatements(const ModuleItem* func,
                             const SubroutineNameScope& where,
                             DiagEngine& diag);

void ReportTaskEnablesOnce(const ModuleItem& func,
                           const SubroutineNameScope& where, DiagEngine& diag);

}  // namespace delta
