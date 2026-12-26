#pragma once

#include <cstddef>
#include <cstdint>
#include <deque>
#include <map>
#include <memory>
#include <optional>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

struct ClassDecl;
struct ClassMember;
struct CompilationUnit;
struct Expr;
struct Stmt;

struct NameScope;

struct HandleClass {
  const ClassDecl* cls = nullptr;
  std::string_view std_class = {};
  const NameScope* inside = nullptr;
};

struct ScopedValue {
  DataTypeKind kind = DataTypeKind::kImplicit;
  std::size_t dims = 0;
  const std::vector<StructMember>* members = nullptr;
  const NameScope* where = nullptr;
  const ClassDecl* cls = nullptr;
  const NameScope* inside = nullptr;
  bool iterator = false;
  std::size_t packed = 0;
  std::string_view std_class = {};
  std::string_view mode = {};
  const DataType* written = nullptr;
  bool overridable = false;
  HandleClass referent = {};
};

enum class SymbolKind : std::uint8_t {
  kOther,
  kData,
  kFunction,
  kType,
  kClass,
  kInstance,
  kValue,
  kNoData,
};

enum class ConstantKind : std::uint8_t {
  kNone,
  kParameter,
  kSpecparam,
  kEnumConstant
};

struct ValueSymbol {
  SymbolKind kind = SymbolKind::kOther;
  const DataType* type = nullptr;
  std::size_t dims = 0;
  const NameScope* where = nullptr;
  const ClassDecl* cls = nullptr;
  std::string_view module = {};
  ScopedValue value = {};
  std::string_view mode = {};
  ConstantKind constant = ConstantKind::kNone;
  const Expr* module_specparam = nullptr;
  const ModuleDecl* nested_module = nullptr;
  const ModuleItem* function = nullptr;
  const Expr* constant_value = nullptr;
  SourceLoc declared_at = {};
  bool is_variable = false;
  bool is_checker_formal = false;
  bool is_overridable = false;
  const ModuleItem* instance = nullptr;
};

struct MethodResult {
  bool is_method = false;
  ScopedValue value = {};
};

struct WildcardImport {
  std::string_view package;
  const NameScope* from;
};

struct NameScope {
  const NameScope* outer = nullptr;
  const ClassDecl* cls = nullptr;
  std::unordered_map<std::string_view, ValueSymbol> names = {};
  std::vector<WildcardImport> wildcards = {};
  std::vector<ImportItem> exports = {};
  const std::vector<ModuleItem*>* items = nullptr;
  const ModuleDecl* module = nullptr;
  bool is_generate_block = false;
  bool is_bound = false;
  std::size_t nesting = 0;
  const NameScope* members = nullptr;
};

struct WrittenArguments {
  const std::vector<DataType>& given;
  const NameScope& where;
  bool names_prefix = false;
};

struct TypeParameter {
  std::string_view name;
  const DataType* default_type;
};

struct BoundScope {
  const NameScope* generic = nullptr;
  const NameScope* outer = nullptr;
  std::deque<DataType> given = {};
  NameScope header = {};
  NameScope members = {};
  std::vector<ScopedValue> values = {};
  std::size_t bound_before = 0;
};

struct GenerateBlockScope {
  NameScope loop = {};
  NameScope block = {};
};

class ValueScopes {
 public:
  explicit ValueScopes(const CompilationUnit& unit);

  const NameScope& Unit() const { return unit_scope_; }

  const NameScope& PackageScope(std::string_view name) const;

  const NameScope& ModuleScope(const ModuleDecl& decl) const;

  const NameScope& ClassScope(const ClassDecl& cls) const;

  const NameScope* ModuleNamed(std::string_view name) const;

  const ClassDecl* ClassNamed(std::string_view name,
                              const NameScope& scope) const;

  const ClassDecl* ClassDeclaredAs(const DataType& named,
                                   const NameScope& scope) const;

  bool NamesType(const DataType& named, const NameScope& scope) const;

  bool NamesNoType(const DataType& named, const NameScope& scope) const;

  const ModuleDecl* ModuleDeclared(std::string_view name,
                                   const NameScope& scope) const;

  void BindTypeParameters() { binds_ = true; }

  bool BindsTypeParameters() const { return binds_; }

  const NameScope* ClassDeclaredIn(const ClassDecl& cls,
                                   const NameScope& outer) const;

  const NameScope& InstanceScope(const ModuleDecl& decl,
                                 const ModuleItem* instance,
                                 const NameScope& from) const;

  const std::vector<const NameScope*>& Specializations() const {
    return specializations_;
  }

  const NameScope& OpenGenerateBlock(const std::vector<ModuleItem*>& items,
                                     std::string_view index,
                                     const NameScope& outer);

  NameScope& OpenLocals(const NameScope& outer);

  const NameScope& KeepLocals(const NameScope& opened);

  void DeclareItems(const std::vector<ModuleItem*>& items, NameScope& scope);

  void DeclareItem(const ModuleItem& item, NameScope& scope);

  void DeclareStmts(const std::vector<Stmt*>& stmts, NameScope& scope);

  ScopedValue ValueOf(const Expr& e, const NameScope& scope) const;

  ScopedValue ValueNamed(std::string_view name, const NameScope& scope) const;

  ScopedValue TypeOf(const DataType& type, const NameScope& scope) const;

  ScopedValue TypeNamedBy(const Expr& prefix, const NameScope& scope) const;

  const NameScope& MembersOf(const ScopedValue& object) const;

  ScopedValue BaseValueOf(const NameScope& members) const;

  ScopedValue StdBaseOf(const ScopedValue& object,
                        std::string_view method) const;

  ScopedValue ObjectReachedBy(std::string_view name,
                              const NameScope& scope) const;

  ValueSymbol SymbolNamedBy(const Expr& e, const NameScope& scope) const;

  ConstantKind ConstantNamedBy(const Expr& name, const NameScope& scope) const;

  ConstantKind ConstantNamed(std::string_view name,
                             const NameScope& scope) const;

  const Expr* ModuleSpecparamValue(std::string_view name,
                                   const NameScope& scope) const;

  bool Declares(std::string_view name, const NameScope& scope) const;

  ValueSymbol SymbolNamed(std::string_view name, const NameScope& scope) const;

  bool DeclaresPackage(std::string_view name) const;

  bool PackageLacks(std::string_view package, std::string_view name) const;

  const ModuleItem* FunctionNamedBy(const Expr& e,
                                    const NameScope& scope) const;

  MethodResult MethodOn(const ScopedValue& receiver, std::string_view name,
                        bool has_with) const;

  void DeclareIterator(const Expr& call, const NameScope& scope,
                       NameScope& with) const;

 private:
  void DeclareModule(const ModuleDecl& decl, const NameScope& outer);

  void DeclareClass(const ClassDecl& cls, NameScope& scope);

  void DeclareClassMember(const ClassMember& member, NameScope& scope);

  void DeclareImplicitNets(const ModuleItem& item, NameScope& scope) const;

  void DeclareImplicitNet(const Expr* net, NameScope& scope) const;

  void DeclareImport(const ImportItem& import, NameScope& scope) const;

  ValueSymbol Find(std::string_view name, const NameScope& scope) const;

  const ValueSymbol* FindHere(std::string_view name,
                              const NameScope& scope) const;

  const ValueSymbol* FindInClass(std::string_view name,
                                 const NameScope& members) const;

  const ValueSymbol* FindInPackage(std::string_view name,
                                   const NameScope& package) const;

  ScopedValue ClassOfSymbol(const ValueSymbol& symbol,
                            const WrittenArguments& arguments) const;

  ValueSymbol FindScoped(std::string_view prefix, std::string_view name,
                         const WrittenArguments& arguments) const;

  ValueSymbol MemberOfClass(const ScopedValue& object,
                            std::string_view name) const;

  ValueSymbol FindQualified(const DataType& type, const NameScope& where) const;

  ScopedValue Resolve(const DataType& type, std::size_t dims,
                      const NameScope& where) const;

  ScopedValue ResolveNames(const DataType& type, std::size_t dims,
                           const NameScope& where) const;

  ScopedValue ResolveName(const DataType& type, const NameScope& where) const;

  ScopedValue TypeOfSymbol(const ValueSymbol& named,
                           std::string_view written) const;

  void TakeReferent(const std::vector<DataType>& given, const NameScope& where,
                    ScopedValue& reference) const;

  void TakeArguments(const ValueSymbol& named,
                     const WrittenArguments& arguments,
                     ScopedValue& value) const;

  const NameScope* SpecializationOf(const ValueSymbol& named,
                                    const WrittenArguments& arguments) const;

  std::unique_ptr<BoundScope> StartBinding(const NameScope& generic,
                                           const NameScope& outer) const;

  const NameScope& Intern(std::unique_ptr<BoundScope> fresh) const;

  void Discard(std::unique_ptr<BoundScope> fresh) const;

  ScopedValue TypeHeldBy(const ValueSymbol& symbol) const;

  void BindTypes(const std::vector<TypeParameter>& parameters,
                 const std::unordered_map<std::string_view, DataType>& given,
                 const NameScope& from, NameScope& into,
                 BoundScope& bound) const;

  const NameScope& BindInstance(
      const ModuleDecl& decl,
      const std::unordered_map<std::string_view, DataType>& given,
      const ModuleItem* instance, const NameScope& from) const;

  void BindInterfacePorts(const ModuleDecl& decl, const ModuleItem& instance,
                          const NameScope& from, BoundScope& bound) const;

  ScopedValue ConnectionOf(const ModuleItem& instance, std::size_t index,
                           std::string_view port, const NameScope& from) const;

  const NameScope* InstanceNamed(const ValueSymbol& symbol) const;

  const NameScope* InterfaceNamed(const DataType& type,
                                  const NameScope& where) const;

  ScopedValue ValueOfSymbol(const ValueSymbol& symbol) const;

  ScopedValue ValueOfIdentifier(const Expr& e, const NameScope& scope) const;

  ScopedValue ValueOfSelect(const Expr& e, const NameScope& scope) const;

  ScopedValue ValueOfAccess(const Expr& access, bool has_with,
                            const NameScope& scope) const;

  ScopedValue ValueOfCast(const Expr& cast, const NameScope& scope) const;

  ScopedValue ValueOfConcatenation(const Expr& e, const NameScope& scope) const;

  ScopedValue ValueOfName(const Expr& name, const Expr& written,
                          const NameScope& scope) const;

  std::optional<ScopedValue> MemberOf(const ScopedValue& holder,
                                      std::string_view name) const;

  std::optional<ScopedValue> StructMemberOf(const ScopedValue& holder,
                                            std::string_view name) const;

  NameScope unit_scope_;
  std::deque<NameScope> package_scopes_;
  std::unordered_map<std::string_view, const NameScope*> packages_;
  std::unordered_map<std::string_view, const ModuleDecl*> module_names_;
  std::unordered_map<const ModuleDecl*, NameScope> modules_;
  std::unordered_map<const ClassDecl*, NameScope> classes_;
  mutable int resolving_ = 0;
  bool binds_ = false;
  mutable std::unordered_map<const NameScope*,
                             std::vector<std::unique_ptr<BoundScope>>>
      bound_;
  mutable std::size_t bound_count_ = 0;
  mutable std::vector<std::unique_ptr<BoundScope>> discarded_;
  std::deque<NameScope> locals_;
  mutable std::vector<const NameScope*> specializations_;
  mutable std::map<
      std::tuple<const ModuleItem*, const NameScope*, const ModuleDecl*>,
      const NameScope*>
      instances_;
  std::map<std::pair<const std::vector<ModuleItem*>*, const NameScope*>,
           GenerateBlockScope>
      generate_blocks_;
};

void DeclareFormals(const std::vector<FunctionArg>& formals, NameScope& scope);

void DeclareResult(const ModuleItem& function, NameScope& scope);

void DeclareOther(std::string_view name, NameScope& scope);

void DeclareData(std::string_view name, const DataType& type, std::size_t dims,
                 NameScope& scope);

bool IsBuiltinMethodNameWithoutArguments(std::string_view name);

ScopedValue EnclosingObject(const NameScope& scope);

ScopedValue ObjectOfClass(const NameScope* members);

}  // namespace delta
